import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.SourceBinding
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.OriginalBounds

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open SourceBinding (originalNames originalForwardPrefix)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option linter.unnecessarySimpa false

private abbrev forward :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
private abbrev limits := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev renamedLimits := sourceBounds originalNames WitnessInput.bounds

private def regions : List RegionName :=
  ["input0", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "vadd",
   "vadd_1", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vbmm", "vbmm_1", "vcat", "vcat_1",
   "vcat_2", "vcat_3", "vmasked_fill", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmul",
   "vmul_1", "vmul_10", "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17",
   "vmul_18", "vmul_19", "vmul_2", "vmul_3", "vmul_4", "vmul_5", "vmul_7", "vmul_8", "vmul_9", "vpow_1",
   "vpow_2", "vrsqrt", "vrsqrt_1", "vsoftmax", "vsub", "vsub_1", "vto_copy", "vto_copy_1", "vto_copy_16",
   "vto_copy_17", "vto_copy_18", "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_3",
   "vto_copy_4", "vto_copy_5", "vtriu"]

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
    Transfers M limits renamedLimits ((forward.drop 80).take 38) := by
  prove_bound_transfer same_bounds

#axiomsClean block3

private theorem block4 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 118).take 41) := by
  prove_bound_transfer same_bounds

#axiomsClean block4

private theorem block5 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 159).take 36) := by
  prove_bound_transfer same_bounds

#axiomsClean block5

private theorem block6 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 195).take 38) := by
  prove_bound_transfer same_bounds

#axiomsClean block6

private theorem block7 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 233).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block7

private theorem block8 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 273).take 40) := by
  prove_bound_transfer same_bounds

#axiomsClean block8

private theorem block9 (M : Algebra Word) :
    Transfers M limits renamedLimits ((forward.drop 313).take 9) := by
  prove_bound_transfer same_bounds

#axiomsClean block9

theorem safe (M : Algebra Word) (s : State Word)
    (checked : Safety.traceSafeList M limits originalForwardPrefix s) :
    Safety.traceSafeList M renamedLimits originalForwardPrefix s := by
  apply trace M limits renamedLimits _ ?_ s checked
  exact (append (block1 M) (append (block2 M) (append (block3 M) (append (block4 M) (append (block5 M) (append (block6 M) (append (block7 M) (append (block8 M) (block9 M)))))))))

#axiomsClean safe

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.OriginalBounds
