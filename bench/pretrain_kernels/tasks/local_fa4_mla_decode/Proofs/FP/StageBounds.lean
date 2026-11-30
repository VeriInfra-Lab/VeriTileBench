import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.WitnessIO

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_fa4_mla_decode.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000

def regionSizes : List (RegionName × Nat) := [
  (("input0":RegionName),2048),
  (("input1":RegionName),65536),
  (("input2":RegionName),16384),
  (("input3":RegionName),524288),
  (("out":RegionName),16384),
  (("vcat":RegionName),18432),
  (("vcat_1":RegionName),589824),
  (("vbmm":RegionName),8192),
  (("vmul":RegionName),8192),
  (("vto_copy":RegionName),8192),
  (("vsoftmax":RegionName),8192),
  (("vto_copy_1":RegionName),8192),
  (("vbmm_1":RegionName),16384),
  (("candidate_vto_copy":RegionName),512),
  (("candidate_vto_copy_1":RegionName),16384),
  (("candidate_vbmm":RegionName),2048),
  (("candidate_vto_copy_2":RegionName),4096),
  (("candidate_vto_copy_3":RegionName),131072),
  (("candidate_vbmm_1":RegionName),2048),
  (("candidate_vadd":RegionName),2048),
  (("candidate_vmul":RegionName),2048),
  (("candidate_vadd_1":RegionName),1),
  (("candidate_vsub":RegionName),1),
  (("candidate_vgt":RegionName),256),
  (("candidate_vmasked_fill":RegionName),2048),
  (("candidate_vsoftmax":RegionName),2048),
  (("candidate_vto_copy_4":RegionName),2048),
  (("candidate_vmm":RegionName),4096),
  (("candidate_vto_copy_5":RegionName),512),
  (("candidate_vto_copy_6":RegionName),16384),
  (("candidate_vbmm_2":RegionName),2048),
  (("candidate_vto_copy_7":RegionName),4096),
  (("candidate_vto_copy_8":RegionName),131072),
  (("candidate_vbmm_3":RegionName),2048),
  (("candidate_vadd_2":RegionName),2048),
  (("candidate_vmul_1":RegionName),2048),
  (("candidate_vadd_3":RegionName),1),
  (("candidate_vsub_1":RegionName),1),
  (("candidate_vgt_1":RegionName),256),
  (("candidate_vmasked_fill_1":RegionName),2048),
  (("candidate_vsoftmax_1":RegionName),2048),
  (("candidate_vto_copy_9":RegionName),2048),
  (("candidate_vmm_1":RegionName),4096),
  (("candidate_vto_copy_10":RegionName),512),
  (("candidate_vto_copy_11":RegionName),16384),
  (("candidate_vbmm_4":RegionName),2048),
  (("candidate_vto_copy_12":RegionName),4096),
  (("candidate_vto_copy_13":RegionName),131072),
  (("candidate_vbmm_5":RegionName),2048),
  (("candidate_vadd_4":RegionName),2048),
  (("candidate_vmul_2":RegionName),2048),
  (("candidate_vadd_5":RegionName),1),
  (("candidate_vsub_2":RegionName),1),
  (("candidate_vgt_2":RegionName),256),
  (("candidate_vmasked_fill_2":RegionName),2048),
  (("candidate_vsoftmax_2":RegionName),2048),
  (("candidate_vto_copy_14":RegionName),2048),
  (("candidate_vmm_2":RegionName),4096),
  (("candidate_vto_copy_15":RegionName),512),
  (("candidate_vto_copy_16":RegionName),16384),
  (("candidate_vbmm_6":RegionName),2048),
  (("candidate_vto_copy_17":RegionName),4096),
  (("candidate_vto_copy_18":RegionName),131072),
  (("candidate_vbmm_7":RegionName),2048),
  (("candidate_vadd_6":RegionName),2048),
  (("candidate_vmul_3":RegionName),2048),
  (("candidate_vadd_7":RegionName),1),
  (("candidate_vsub_3":RegionName),1),
  (("candidate_vgt_3":RegionName),256),
  (("candidate_vmasked_fill_3":RegionName),2048),
  (("candidate_vsoftmax_3":RegionName),2048),
  (("candidate_vto_copy_19":RegionName),2048),
  (("candidate_vmm_3":RegionName),4096),
  (("candidate_vcat":RegionName),16384)]

def Fits (b : RegionName→Nat) : Prop :=
  ∀ (r : RegionName) (n : Nat), (r,n)∈regionSizes → n ≤ b r

theorem witness_fits : Fits bounds := by
  intro r n listed
  simp only [regionSizes,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    cases h <;> decide +kernel

#axiomsClean witness_fits
end
end VeriTile.Triton.FP.FA4MLA.Decode
