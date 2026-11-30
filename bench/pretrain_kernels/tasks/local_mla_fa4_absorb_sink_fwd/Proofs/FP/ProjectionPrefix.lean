import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.PrefixFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.ProjectionPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp model witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Triton.FP.StaticRegionFrame (avoidsRegion run_preserves)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs Prepared)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private def regions : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6",
    "vadd", "vadd_1", "vmul", "vmul_1", "vmul_2", "vmul_3", "vmul_4", "vmul_5", "vmul_6",
    "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6",
    "candidate_vadd", "candidate_vadd_1", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_2",
    "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6",
    "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3",
    "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6"]

private theorem same_bounds (r : RegionName) (present : r ∈ regions) :
    ProjectionPrelude.bounds r = WitnessInput.bounds r := by
  have checked : regions.all (fun name =>
      decide (ProjectionPrelude.bounds name = WitnessInput.bounds name)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

private theorem original_source :
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.take 80 =
      Kernels.original.surfaceBody.take 80 := rfl

private theorem candidate_source :
    VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody.take 80 =
      Kernels.candidate.surfaceBody.take 80 := rfl

private theorem original_first (M : Algebra Word) :
    Transfers M ProjectionPrelude.bounds WitnessInput.bounds (Kernels.original.surfaceBody.take 40) := by
  prove_bound_transfer same_bounds

private theorem original_second (M : Algebra Word) :
    Transfers M ProjectionPrelude.bounds WitnessInput.bounds ((Kernels.original.surfaceBody.drop 40).take 40) := by
  prove_bound_transfer same_bounds

private theorem candidate_first (M : Algebra Word) :
    Transfers M ProjectionPrelude.bounds WitnessInput.bounds (Kernels.candidate.surfaceBody.take 40) := by
  prove_bound_transfer same_bounds

private theorem candidate_second (M : Algebra Word) :
    Transfers M ProjectionPrelude.bounds WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop 40).take 40) := by
  prove_bound_transfer same_bounds

private theorem original_slices :
    Kernels.original.surfaceBody.take 40 ++ (Kernels.original.surfaceBody.drop 40).take 40 =
      Kernels.original.surfaceBody.take 80 := rfl

private theorem candidate_slices :
    Kernels.candidate.surfaceBody.take 40 ++ (Kernels.candidate.surfaceBody.drop 40).take 40 =
      Kernels.candidate.surfaceBody.take 80 := rfl

private theorem original_avoids :
    (Kernels.original.surfaceBody.take 80).all (avoidsRegion "parameter7") = Bool.true := rfl

private theorem candidate_avoids :
    (Kernels.candidate.surfaceBody.take 80).all (avoidsRegion "parameter7") = Bool.true := rfl

theorem original (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model (witnessRest rest)) WitnessInput.bounds (Kernels.original.surfaceBody.take 80) s t ∧
      Prepared "" t ∧ MemoryAs t "parameter7" 8 (fun _ => fp negativeInfinity) := by
  obtain ⟨t,ran,packed⟩ := ProjectionOriginal.execute rest s inputs
  rw [original_source] at ran
  have valid : Transfers (model (witnessRest rest)) ProjectionPrelude.bounds WitnessInput.bounds
      (Kernels.original.surfaceBody.take 80) := by
    rw [← original_slices]
    exact append (original_first _) (original_second _)
  refine ⟨t, ⟨ran.ran, trace _ _ _ _ valid _ ran.safe⟩, packed, ?_⟩
  intro i inside
  exact (run_preserves _ original_avoids ran.ran i).trans (sink i inside)

theorem candidate (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (model (witnessRest rest)) WitnessInput.bounds (Kernels.candidate.surfaceBody.take 80) s t ∧
      Prepared "candidate_" t ∧ MemoryAs t "parameter7" 8 (fun _ => fp negativeInfinity) := by
  obtain ⟨t,ran,packed⟩ := ProjectionCandidate.execute rest s inputs
  rw [candidate_source] at ran
  have valid : Transfers (model (witnessRest rest)) ProjectionPrelude.bounds WitnessInput.bounds
      (Kernels.candidate.surfaceBody.take 80) := by
    rw [← candidate_slices]
    exact append (candidate_first _) (candidate_second _)
  refine ⟨t, ⟨ran.ran, trace _ _ _ _ valid _ ran.safe⟩, packed, ?_⟩
  intro i inside
  exact (run_preserves _ candidate_avoids ran.ran i).trans (sink i inside)

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.ProjectionPrefix
