import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WitnessIO

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.FPWitness (bounds)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000

def regionSizes : List (RegionName × Nat) := [
  (("input0":RegionName),131072),
  (("input1":RegionName),16384),
  (("input2":RegionName),1048576),
  (("input3":RegionName),131072),
  (("out":RegionName),1048576),
  (("vcat":RegionName),1179648),
  (("vcat_1":RegionName),147456),
  (("vtriu":RegionName),16384),
  (("vmasked_fill":RegionName),32768),
  (("vbmm":RegionName),262144),
  (("vmul":RegionName),262144),
  (("vadd":RegionName),262144),
  (("vto_copy":RegionName),262144),
  (("vsoftmax":RegionName),262144),
  (("vto_copy_1":RegionName),262144),
  (("vbmm_1":RegionName),1048576),
  (("candidate_vto_copy":RegionName),65536),
  (("candidate_vto_copy_1":RegionName),8192),
  (("candidate_vbmm":RegionName),131072),
  (("candidate_vto_copy_2":RegionName),524288),
  (("candidate_vto_copy_3":RegionName),65536),
  (("candidate_vbmm_1":RegionName),131072),
  (("candidate_vadd":RegionName),131072),
  (("candidate_vmul":RegionName),131072),
  (("candidate_vadd_1":RegionName),128),
  (("candidate_vsub":RegionName),128),
  (("candidate_vgt":RegionName),16384),
  (("candidate_vmasked_fill":RegionName),131072),
  (("candidate_vsoftmax":RegionName),131072),
  (("candidate_vto_copy_4":RegionName),131072),
  (("candidate_vmm":RegionName),524288),
  (("candidate_vto_copy_5":RegionName),65536),
  (("candidate_vto_copy_6":RegionName),8192),
  (("candidate_vbmm_2":RegionName),131072),
  (("candidate_vto_copy_7":RegionName),524288),
  (("candidate_vto_copy_8":RegionName),65536),
  (("candidate_vbmm_3":RegionName),131072),
  (("candidate_vadd_2":RegionName),131072),
  (("candidate_vmul_1":RegionName),131072),
  (("candidate_vadd_3":RegionName),128),
  (("candidate_vsub_1":RegionName),128),
  (("candidate_vgt_1":RegionName),16384),
  (("candidate_vmasked_fill_1":RegionName),131072),
  (("candidate_vsoftmax_1":RegionName),131072),
  (("candidate_vto_copy_9":RegionName),131072),
  (("candidate_vmm_1":RegionName),524288),
  (("candidate_vcat":RegionName),1048576)]

def Fits (b : RegionName→Nat) : Prop :=
  ∀ (r : RegionName) (n : Nat), (r,n)∈regionSizes → n ≤ b r

theorem witness_fits : Fits bounds := by
  intro r n listed
  simp only [regionSizes,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    cases h <;> decide +kernel

#axiomsClean witness_fits
end
end VeriTile.Triton.FP.FA4MLA.Prefill
