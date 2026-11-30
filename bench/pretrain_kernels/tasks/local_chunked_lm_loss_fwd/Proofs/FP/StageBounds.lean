import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.WitnessIO

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_fwd.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000

def regionSizes : List (RegionName × Nat) := [
  (("parameter0":RegionName),65536),
  (("parameter1":RegionName),320),
  (("parameter2":RegionName),320),
  (("input0":RegionName),20480),
  (("out":RegionName),1),
  (("vmul":RegionName),65536),
  (("vgt":RegionName),320),
  (("vto_copy":RegionName),320),
  (("vmm":RegionName),327680),
  (("vto_copy_1":RegionName),327680),
  (("vmax_1_value":RegionName),320),
  (("vmax_1_index":RegionName),320),
  (("vsub":RegionName),327680),
  (("vexp":RegionName),327680),
  (("vsum_1":RegionName),320),
  (("vlog":RegionName),320),
  (("vgather":RegionName),320),
  (("vsub_1":RegionName),320),
  (("vsub_2":RegionName),320),
  (("vneg":RegionName),320),
  (("vmul_1":RegionName),320),
  (("vsum_2":RegionName),1),
  (("candidate_vmul":RegionName),65536),
  (("candidate_vgt":RegionName),320),
  (("candidate_vto_copy":RegionName),320),
  (("candidate_vmm":RegionName),98304),
  (("candidate_vto_copy_1":RegionName),98304),
  (("candidate_vmax_1_value":RegionName),96),
  (("candidate_vmax_1_index":RegionName),96),
  (("candidate_vsub":RegionName),98304),
  (("candidate_vexp":RegionName),98304),
  (("candidate_vsum_1":RegionName),96),
  (("candidate_vlog":RegionName),96),
  (("candidate_vgather":RegionName),96),
  (("candidate_vsub_1":RegionName),96),
  (("candidate_vsub_2":RegionName),96),
  (("candidate_vneg":RegionName),96),
  (("candidate_vmul_1":RegionName),96),
  (("candidate_vsum_2":RegionName),1),
  (("candidate_vadd":RegionName),1),
  (("candidate_vmm_1":RegionName),98304),
  (("candidate_vto_copy_2":RegionName),98304),
  (("candidate_vmax_2_value":RegionName),96),
  (("candidate_vmax_2_index":RegionName),96),
  (("candidate_vsub_3":RegionName),98304),
  (("candidate_vexp_1":RegionName),98304),
  (("candidate_vsum_3":RegionName),96),
  (("candidate_vlog_1":RegionName),96),
  (("candidate_vgather_1":RegionName),96),
  (("candidate_vsub_4":RegionName),96),
  (("candidate_vsub_5":RegionName),96),
  (("candidate_vneg_1":RegionName),96),
  (("candidate_vmul_2":RegionName),96),
  (("candidate_vsum_4":RegionName),1),
  (("candidate_vadd_1":RegionName),1),
  (("candidate_vmm_2":RegionName),98304),
  (("candidate_vto_copy_3":RegionName),98304),
  (("candidate_vmax_3_value":RegionName),96),
  (("candidate_vmax_3_index":RegionName),96),
  (("candidate_vsub_6":RegionName),98304),
  (("candidate_vexp_2":RegionName),98304),
  (("candidate_vsum_5":RegionName),96),
  (("candidate_vlog_2":RegionName),96),
  (("candidate_vgather_2":RegionName),96),
  (("candidate_vsub_7":RegionName),96),
  (("candidate_vsub_8":RegionName),96),
  (("candidate_vneg_2":RegionName),96),
  (("candidate_vmul_3":RegionName),96),
  (("candidate_vsum_6":RegionName),1),
  (("candidate_vadd_2":RegionName),1),
  (("candidate_vmm_3":RegionName),32768),
  (("candidate_vto_copy_4":RegionName),32768),
  (("candidate_vmax_4_value":RegionName),32),
  (("candidate_vmax_4_index":RegionName),32),
  (("candidate_vsub_9":RegionName),32768),
  (("candidate_vexp_3":RegionName),32768),
  (("candidate_vsum_7":RegionName),32),
  (("candidate_vlog_3":RegionName),32),
  (("candidate_vgather_3":RegionName),32),
  (("candidate_vsub_10":RegionName),32),
  (("candidate_vsub_11":RegionName),32),
  (("candidate_vneg_3":RegionName),32),
  (("candidate_vmul_4":RegionName),32),
  (("candidate_vsum_8":RegionName),1),
  (("candidate_vadd_3":RegionName),1)]

def Fits (b : RegionName→Nat) : Prop :=
  ∀ (r : RegionName) (n : Nat), (r,n)∈regionSizes → n ≤ b r

theorem witness_fits : Fits bounds := by
  intro r n listed
  simp only [regionSizes,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    cases h <;> decide +kernel

#axiomsClean witness_fits
end
end VeriTile.Triton.FP.ChunkedLM
