import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferencePrefixSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

abbrev former := local_mla_fa4_absorb_fwd.WitnessInput.bounds
abbrev limits := WitnessBounds.bounds
abbrev body := local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody
abbrev slice (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6", "vadd", "vadd_1",
   "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6",
   "vbmm", "vcat", "vcat_1", "vcat_2", "vcat_3",
   "vmasked_fill", "vmean", "vmean_1", "vmm", "vmm_1",
   "vmm_2", "vmm_3", "vmul", "vmul_1", "vmul_10",
   "vmul_11", "vmul_12", "vmul_13", "vmul_14", "vmul_15",
   "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_2",
   "vmul_3", "vmul_4", "vmul_5", "vmul_6", "vmul_7",
   "vmul_8", "vmul_9", "vpow_1", "vpow_2", "vrsqrt",
   "vrsqrt_1", "vsoftmax", "vsub", "vsub_1", "vto_copy",
   "vto_copy_1", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_19",
   "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_3", "vto_copy_4",
   "vto_copy_5", "vto_copy_6", "vtriu"]

private theorem checked :
    ports.all (fun r => decide (former r = limits r)) = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (present : r ∈ ports) : former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp checked r present)

#axiomsClean capacity
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferencePrefixSource
