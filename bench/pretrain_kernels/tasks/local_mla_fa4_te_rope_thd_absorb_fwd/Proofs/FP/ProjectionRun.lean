import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ProjectionRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionRun

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 17000000
attribute [local irreducible] Transfers

private def ports : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6",
   "vadd", "vadd_1", "vmul", "vmul_1", "vmul_2", "vmul_3", "vmul_4", "vmul_5", "vmul_6",
   "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6",
   "candidate_vadd", "candidate_vadd_1", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_2",
   "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4",
   "candidate_vto_copy_5", "candidate_vto_copy_6"]

private abbrev sourceBounds :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.BufferBounds.bounds
private abbrev backend :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ProjectionRun.backend
private abbrev targetBounds :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds

private theorem same_bound (region : RegionName) (member : region ∈ ports) :
    sourceBounds region = targetBounds region := by
  have checked : ports.all (fun p => decide (sourceBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region member)

private abbrev referenceSource :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.original.surfaceBody
private abbrev candidateSource :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody

private theorem reference_source (shifted : Bool) :
    referenceSource.take 80 = (SourceLayout.referenceBody shifted).take 80 := by
  cases shifted <;> rfl

private theorem candidate_source (shifted : Bool) :
    candidateSource.take 80 = (SourceLayout.candidateBody shifted).take 80 := by
  cases shifted <;> rfl

private theorem three_slices (code : List ComputeStmt) :
    (code.take 32) ++ ((code.drop 32).take 32 ++ (code.drop 64).take 16) = code.take 80 := by
  rw [List.take_add (l := code) (i := 32) (j := 48)]
  congr 1
  rw [List.take_add (l := code.drop 32) (i := 32) (j := 16), List.drop_drop]

private theorem reference_part0 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((referenceSource.drop 0).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean reference_part0

private theorem reference_part1 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((referenceSource.drop 32).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean reference_part1

private theorem reference_part2 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((referenceSource.drop 64).take 16) := by
  prove_bound_transfer same_bound

#axiomsClean reference_part2

theorem original (shifted : Bool) (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) targetBounds ((SourceLayout.referenceBody shifted).take 80) s t ∧
      Prepared "" t := by
  let M := backend rest
  obtain ⟨t, checked, data⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ProjectionRun.original rest s input
  have portsSafe : Transfers M sourceBounds targetBounds (referenceSource.take 80) := by
    rw [← three_slices]
    exact append (reference_part0 M) (append (reference_part1 M) (reference_part2 M))
  have safe := trace M sourceBounds targetBounds (referenceSource.take 80) portsSafe s checked.safe
  refine ⟨t, ?_, data⟩
  rw [← reference_source]
  exact ⟨checked.ran, safe⟩

#axiomsClean reference_source
#axiomsClean original

private theorem candidate_part0 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((candidateSource.drop 0).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean candidate_part0

private theorem candidate_part1 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((candidateSource.drop 32).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean candidate_part1

private theorem candidate_part2 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((candidateSource.drop 64).take 16) := by
  prove_bound_transfer same_bound

#axiomsClean candidate_part2

theorem candidate (shifted : Bool) (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) targetBounds ((SourceLayout.candidateBody shifted).take 80) s t ∧
      Prepared "candidate_" t := by
  let M := backend rest
  obtain ⟨t, checked, data⟩ :=
    VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ProjectionRun.candidate rest s input
  have portsSafe : Transfers M sourceBounds targetBounds (candidateSource.take 80) := by
    rw [← three_slices]
    exact append (candidate_part0 M) (append (candidate_part1 M) (candidate_part2 M))
  have safe := trace M sourceBounds targetBounds (candidateSource.take 80) portsSafe s checked.safe
  refine ⟨t, ?_, data⟩
  rw [← candidate_source]
  exact ⟨checked.ran, safe⟩

#axiomsClean candidate_source
#axiomsClean candidate

#axiomsClean same_bound
#axiomsClean three_slices

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ProjectionRun
