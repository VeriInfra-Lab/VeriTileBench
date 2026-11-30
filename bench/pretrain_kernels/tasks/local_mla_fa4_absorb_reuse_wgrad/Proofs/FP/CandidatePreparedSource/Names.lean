import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparedSource

open VeriTile Triton FP.Structural

open VeriTile.Triton.FP.PermutePair (Word)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

abbrev donorBody := local_mla_fa4_absorb_wgrad.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd", "candidate_vadd_1", "candidate_vadd_2", "candidate_vadd_3",
   "candidate_vadd_4", "candidate_vadd_5", "candidate_vcat", "candidate_vcat_1",
   "candidate_vmean", "candidate_vmean_1", "candidate_vmm", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmul", "candidate_vmul_1", "candidate_vmul_10",
   "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14",
   "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18",
   "candidate_vmul_2", "candidate_vmul_3", "candidate_vmul_4", "candidate_vmul_5",
   "candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9",
   "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1",
   "candidate_vsub", "candidate_vsub_1", "candidate_vto_copy", "candidate_vto_copy_1",
   "candidate_vto_copy_16", "candidate_vto_copy_17", "candidate_vto_copy_18", "candidate_vto_copy_19",
   "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_3", "candidate_vto_copy_4",
   "candidate_vto_copy_6", "input0", "parameter0", "parameter1",
   "parameter2", "parameter3", "parameter4", "parameter5",
   "parameter6"]

private theorem capacities :
    ports.all (fun r => decide (former r = limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparedSource
