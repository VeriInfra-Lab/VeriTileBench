import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.CandidateBounds

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds

private abbrev sourceLimits : RegionName → Nat := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.WitnessInput.bounds
private abbrev targetLimits : RegionName → Nat := FPWitness.bounds
private abbrev program := Kernels.candidate.surfaceBody

set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option pp.maxSteps 200

private def regions : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4",
   "candidate_vadd_5", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9",
   "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vcat",
   "candidate_vcat_1", "candidate_vcat_2", "candidate_vgt", "candidate_vgt_1", "candidate_vmasked_fill_2",
   "candidate_vmasked_fill_3", "candidate_vmean", "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmm_3", "candidate_vmm_4", "candidate_vmm_5", "candidate_vmm_6",
   "candidate_vmm_7", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11",
   "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16",
   "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_2", "candidate_vmul_20",
   "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5", "candidate_vmul_6", "candidate_vmul_7",
   "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt",
   "candidate_vrsqrt_1", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsub", "candidate_vsub_1",
   "candidate_vsub_2", "candidate_vsub_3", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16",
   "candidate_vto_copy_17", "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20",
   "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25",
   "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_3",
   "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "input0", "out",
   "parameter0", "parameter1", "parameter2", "parameter3", "parameter4",
   "parameter5", "parameter6"]

private theorem same_bounds (r : RegionName) (member : r ∈ regions) : sourceLimits r = targetLimits r := by
  have all : regions.all (fun p => decide (sourceLimits p = targetLimits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

attribute [local irreducible] Transfers

private theorem block0 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 0).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block0

private theorem block1 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 45).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block1

private theorem block2 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 90).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block2

private theorem block3 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 135).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block3

private theorem block4 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 180).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block4

private theorem block5 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 225).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block5

private theorem block6 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 270).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block6

private theorem block7 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 315).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block7

private theorem block8 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 360).take 45) := by
  prove_bound_transfer same_bounds

#axiomsClean block8

private theorem block9 (M : Algebra Word) :
    Transfers M sourceLimits targetLimits ((program.drop 405).take 42) := by
  prove_bound_transfer same_bounds

#axiomsClean block9

private theorem stage_partition :
    (((program.drop 0).take 45) ++ (((program.drop 45).take 45) ++ (((program.drop 90).take 45) ++ (((program.drop 135).take 45) ++ (((program.drop 180).take 45) ++ (((program.drop 225).take 45) ++ (((program.drop 270).take 45) ++ (((program.drop 315).take 45) ++ (((program.drop 360).take 45) ++ (((program.drop 405).take 42))))))))))) = program := rfl

theorem safe (M : Algebra Word) (s : State Word)
    (proved : Safety.traceSafeList M sourceLimits Kernels.candidate.surfaceBody s) :
    Safety.traceSafeList M targetLimits Kernels.candidate.surfaceBody s := by
  have covered : Transfers M sourceLimits targetLimits program :=
    stage_partition ▸ VeriTile.Triton.FP.AbsorbCandidateBounds.append (block0 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block1 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block2 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block3 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block4 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block5 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block6 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block7 M) (VeriTile.Triton.FP.AbsorbCandidateBounds.append (block8 M) (block9 M)))))))))
  exact trace M sourceLimits targetLimits program covered s proved

#axiomsClean safe
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.CandidateBounds
