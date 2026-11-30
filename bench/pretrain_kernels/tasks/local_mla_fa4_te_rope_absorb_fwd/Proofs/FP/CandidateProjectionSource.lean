import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateProjectionSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 19000000
attribute [local irreducible] Transfers

private abbrev source := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev target := Kernels.candidate.surfaceBody
private abbrev sourceBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput.bounds
private abbrev targetBounds := BufferBounds.bounds

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_2",
   "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6", "candidate_vto_copy",
   "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4",
   "candidate_vto_copy_5", "candidate_vto_copy_6", "parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6"]

private theorem same_bound (region : RegionName) (member : region ∈ ports) :
    sourceBounds region = targetBounds region := by
  have checked : ports.all (fun p => decide (sourceBounds p = targetBounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region member)

private theorem exact_source : (source.take 80) = (target.take 80) := rfl

private theorem part0 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 0).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part0

private theorem part1 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 32).take 32) := by
  prove_bound_transfer same_bound

#axiomsClean part1

private theorem part2 (M : Algebra Word) :
    Transfers M sourceBounds targetBounds ((source.drop 64).take 16) := by
  prove_bound_transfer same_bound

#axiomsClean part2

private theorem partition : ((source.drop 0).take 32) ++ (((source.drop 32).take 32) ++ (((source.drop 64).take 16))) = (source.take 80) := rfl

/-- Transport the trace across the exact typed statement list and its declared buffer bounds. -/
theorem transfer (M : Algebra Word) {initial finished : State Word}
    (checked : Trace M sourceBounds (source.take 80) initial finished) :
    Trace M targetBounds (target.take 80) initial finished := by
  have portSafety : Transfers M sourceBounds targetBounds (source.take 80) := by
    rw [← partition]
    exact append (part0 M) (append (part1 M) (part2 M))
  have safe := trace M sourceBounds targetBounds (source.take 80) portSafety initial checked.safe
  rw [← exact_source]
  exact ⟨checked.ran, safe⟩

#axiomsClean transfer

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateProjectionSource
