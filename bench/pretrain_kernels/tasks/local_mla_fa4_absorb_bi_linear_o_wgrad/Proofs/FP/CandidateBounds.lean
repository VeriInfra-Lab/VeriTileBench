import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SourceBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateBounds

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open SourceBinding (candidateNames candidateForwardPrefix)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option linter.unnecessarySimpa false

private abbrev forward :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev renamedLimits := sourceBounds candidateNames WitnessInput.bounds

private def regions : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4",
   "candidate_vadd_5", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9",
   "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vcat",
   "candidate_vcat_1", "candidate_vcat_2", "candidate_vgt", "candidate_vgt_1",
   "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmean", "candidate_vmean_1",
   "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmm_3", "candidate_vmm_4",
   "candidate_vmm_5", "candidate_vmm_6", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10",
   "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14",
   "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18",
   "candidate_vmul_19", "candidate_vmul_2", "candidate_vmul_20", "candidate_vmul_3", "candidate_vmul_4",
   "candidate_vmul_5", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1",
   "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsoftmax",
   "candidate_vsoftmax_1", "candidate_vsub", "candidate_vsub_1", "candidate_vsub_2", "candidate_vsub_3",
   "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16", "candidate_vto_copy_17",
   "candidate_vto_copy_18", "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20",
   "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24",
   "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28",
   "candidate_vto_copy_29", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5",
   "input0", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5"]

private theorem same_bounds (r : RegionName) (member : r ∈ regions) : limits r = renamedLimits r := by
  have checked : regions.all (fun port => decide (limits port = renamedLimits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

attribute [local irreducible] Transfers

private theorem block1 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 0).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block1

private theorem block2 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 45).take 30) := by
  prove_bound_transfer same_bounds

#axiomsClean block2

private theorem block3 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 80).take 39) := by
  prove_bound_transfer same_bounds

#axiomsClean block3

private theorem block4 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 119).take 42) := by
  prove_bound_transfer same_bounds

#axiomsClean block4

private theorem block5 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 161).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block5

private theorem block6 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 201).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block6

private theorem block7 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 241).take 38) := by
  prove_bound_transfer same_bounds

#axiomsClean block7

private theorem block8 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 279).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block8

private theorem block9 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 319).take 38) := by
  prove_bound_transfer same_bounds

#axiomsClean block9

private theorem block10 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 357).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block10

private theorem block11 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 397).take 38) := by
  prove_bound_transfer same_bounds

#axiomsClean block11

theorem safe (M : Algebra Word) (s : State Word)
    (checked : Safety.traceSafeList M limits candidateForwardPrefix s) :
    Safety.traceSafeList M renamedLimits candidateForwardPrefix s := by
  apply trace M limits renamedLimits _ ?_ s checked
  exact (append (block1 M) (append (block2 M) (append (block3 M) (append (block4 M) (append (block5 M) (append (block6 M) (append (block7 M) (append (block8 M) (append (block9 M) (append (block10 M) (block11 M)))))))))))

#axiomsClean safe

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CandidateBounds
