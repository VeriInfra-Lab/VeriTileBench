import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.SavedSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

abbrev donorBody := Kernels.candidate.surfaceBody
abbrev targetBody := local_mla_fa4_absorb_sink_dx.Kernels.candidate.surfaceBody
abbrev former := WitnessInput.bounds
abbrev limits := local_mla_fa4_absorb_sink_dx.WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["1024", "1048576", "128", "131072",
   "1536", "2", "2048", "256",
   "294912", "32768", "393216", "512",
   "524288", "576", "65536", "73728",
   "8", "candidate_vadd", "candidate_vadd_1", "candidate_vadd_2",
   "candidate_vadd_3", "candidate_vmean", "candidate_vmean_1", "candidate_vmm",
   "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul", "candidate_vmul_1",
   "candidate_vmul_2", "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5",
   "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9",
   "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_14", "candidate_vto_copy_18",
   "candidate_vto_copy_19", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_3",
   "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "input0",
   "parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6", "parameter7"]

private theorem capacities :
    ports.all (fun r => decide (former r = limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.SavedSource
