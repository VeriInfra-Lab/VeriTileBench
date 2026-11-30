import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

abbrev donorBody := local_mla_fa4_absorb_sink_fwd.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_sink_fwd.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "parameter0", "parameter1", "parameter2",
   "parameter3", "parameter4", "parameter5", "parameter6",
   "parameter7", "vadd", "vadd_1", "vadd_2",
   "vadd_3", "vadd_4", "vadd_5", "vadd_6",
   "vbmm", "vcat", "vcat_1", "vcat_2",
   "vcat_3", "vmasked_fill", "vmean", "vmean_1",
   "vmm", "vmm_1", "vmm_2", "vmm_3",
   "vmul", "vmul_1", "vmul_10", "vmul_11",
   "vmul_12", "vmul_13", "vmul_14", "vmul_15",
   "vmul_16", "vmul_17", "vmul_18", "vmul_19",
   "vmul_2", "vmul_20", "vmul_3", "vmul_4",
   "vmul_5", "vmul_6", "vmul_7", "vmul_8",
   "vmul_9", "vpow_1", "vpow_2", "vrsqrt",
   "vrsqrt_1", "vsub", "vsub_1", "vto_copy",
   "vto_copy_1", "vto_copy_14", "vto_copy_18", "vto_copy_19",
   "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_3",
   "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtriu"]

private theorem capacities :
    ports.all (fun r => decide (former r = limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource
