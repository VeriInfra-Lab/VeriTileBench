import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource

open VeriTile Triton FP.Structural

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

abbrev former := local_mla_fa4_hd256_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessBounds.bounds
abbrev donor := local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody
abbrev body := Kernels.candidate.surfaceBody
abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_14", "candidate_vadd_19", "candidate_vadd_21", "candidate_vadd_22",
   "candidate_vadd_23", "candidate_vcat_12", "candidate_vdiv", "candidate_vdiv_1",
   "candidate_vmm_10", "candidate_vmm_11", "candidate_vmm_9", "candidate_vmul_41",
   "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45",
   "candidate_vmul_46", "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49",
   "candidate_vmul_50", "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53",
   "candidate_vmul_54", "candidate_vpow_3", "candidate_vpow_4", "candidate_vpow_5",
   "candidate_vpow_6", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsum_4",
   "candidate_vsum_5", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16",
   "candidate_vto_copy_18", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_52",
   "candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "out"]

theorem capacity (r : RegionName) (present : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun r => decide (former r = limits r)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

#axiomsClean capacity
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateRmsSource
