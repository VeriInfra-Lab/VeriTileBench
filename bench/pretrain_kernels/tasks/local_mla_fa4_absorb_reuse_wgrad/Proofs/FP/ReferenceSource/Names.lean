import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.ReferenceSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

abbrev donorBody := local_mla_fa4_absorb_wgrad.Kernels.original.surfaceBody
abbrev targetBody := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["0", "1", "1024", "1048576",
   "128", "129", "131072", "1536",
   "16", "16384", "192", "196608",
   "2", "2048", "24576", "256",
   "262144", "294912", "32", "32768",
   "393216", "4096", "512", "513",
   "524288", "576", "64", "65536",
   "73728", "8", "8192", "input0",
   "input1", "out", "parameter0", "parameter1",
   "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6", "vadd", "vadd_1", "vadd_2",
   "vadd_3", "vadd_4", "vadd_5", "vadd_6",
   "vbmm", "vbmm_2", "vbmm_3", "vbmm_4",
   "vcat", "vcat_1", "vcat_2", "vcat_3",
   "vcat_4", "vmasked_fill", "vmean", "vmean_1",
   "vmm", "vmm_1", "vmm_2", "vmm_3",
   "vmm_5", "vmm_6", "vmul", "vmul_1",
   "vmul_10", "vmul_11", "vmul_12", "vmul_13",
   "vmul_14", "vmul_15", "vmul_16", "vmul_17",
   "vmul_18", "vmul_19", "vmul_2", "vmul_20",
   "vmul_3", "vmul_4", "vmul_5", "vmul_6",
   "vmul_7", "vmul_8", "vmul_9", "vpow_1",
   "vpow_2", "vrsqrt", "vrsqrt_1", "vsoftmax",
   "vsoftmax_backward_data", "vsub", "vsub_1", "vto_copy",
   "vto_copy_1", "vto_copy_16", "vto_copy_17", "vto_copy_18",
   "vto_copy_19", "vto_copy_2", "vto_copy_20", "vto_copy_21",
   "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_3",
   "vto_copy_4", "vto_copy_6", "vtriu"]

private theorem capacities :
    ports.all (fun r => decide (former r = limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.ReferenceSource
