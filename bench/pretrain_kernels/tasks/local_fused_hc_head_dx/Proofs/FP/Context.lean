import bench.pretrain_kernels.tasks.local_fused_hc_head_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadDx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000


structure Capacities (bounds : RegionName→Nat) : Prop where
  input0 : 67108864 ≤ bounds "input0"
  input1 : 32768 ≤ bounds "input1"
  input2 : 1 ≤ bounds "input2"
  input3 : 4 ≤ bounds "input3"
  input4 : 16777216 ≤ bounds "input4"
  out : 67108864 ≤ bounds "out"
  vto_copy : 67108864 ≤ bounds "vto_copy"
  vpow_1 : 67108864 ≤ bounds "vpow_1"
  vmean : 8192 ≤ bounds "vmean"
  vadd : 8192 ≤ bounds "vadd"
  vrsqrt : 8192 ≤ bounds "vrsqrt"
  vmm : 32768 ≤ bounds "vmm"
  vmul : 32768 ≤ bounds "vmul"
  vmul_1 : 32768 ≤ bounds "vmul_1"
  vadd_1 : 32768 ≤ bounds "vadd_1"
  vsigmoid : 32768 ≤ bounds "vsigmoid"
  vadd_2 : 32768 ≤ bounds "vadd_2"
  vto_copy_2 : 16777216 ≤ bounds "vto_copy_2"
  vmul_3 : 67108864 ≤ bounds "vmul_3"
  vmul_4 : 67108864 ≤ bounds "vmul_4"
  vsum_2 : 32768 ≤ bounds "vsum_2"
  vsigmoid_backward : 32768 ≤ bounds "vsigmoid_backward"
  vmul_5 : 32768 ≤ bounds "vmul_5"
  vmul_6 : 32768 ≤ bounds "vmul_6"
  vmul_7 : 32768 ≤ bounds "vmul_7"
  vsum_3 : 8192 ≤ bounds "vsum_3"
  vmm_1 : 67108864 ≤ bounds "vmm_1"
  vadd_3 : 67108864 ≤ bounds "vadd_3"
  vpow_2 : 8192 ≤ bounds "vpow_2"
  vmul_8 : 8192 ≤ bounds "vmul_8"
  vmul_9 : 8192 ≤ bounds "vmul_9"
  vdiv : 67108864 ≤ bounds "vdiv"
  vpow_3 : 67108864 ≤ bounds "vpow_3"
  vmul_10 : 67108864 ≤ bounds "vmul_10"
  vmul_11 : 67108864 ≤ bounds "vmul_11"
  vadd_4 : 67108864 ≤ bounds "vadd_4"
  vto_copy_3 : 67108864 ≤ bounds "vto_copy_3"
  candidate_vto_copy : 67108864 ≤ bounds "candidate_vto_copy"
  candidate_vpow_1 : 67108864 ≤ bounds "candidate_vpow_1"
  candidate_vmean : 8192 ≤ bounds "candidate_vmean"
  candidate_vadd : 8192 ≤ bounds "candidate_vadd"
  candidate_vrsqrt : 8192 ≤ bounds "candidate_vrsqrt"
  candidate_vmm : 32768 ≤ bounds "candidate_vmm"
  candidate_vmul : 32768 ≤ bounds "candidate_vmul"
  candidate_vmul_1 : 32768 ≤ bounds "candidate_vmul_1"
  candidate_vadd_1 : 32768 ≤ bounds "candidate_vadd_1"
  candidate_vsigmoid : 32768 ≤ bounds "candidate_vsigmoid"
  candidate_vadd_2 : 32768 ≤ bounds "candidate_vadd_2"
  candidate_vto_copy_2 : 16777216 ≤ bounds "candidate_vto_copy_2"
  candidate_vmul_3 : 67108864 ≤ bounds "candidate_vmul_3"
  candidate_vmul_4 : 67108864 ≤ bounds "candidate_vmul_4"
  candidate_vsum_2 : 32768 ≤ bounds "candidate_vsum_2"
  candidate_vsigmoid_backward : 32768 ≤ bounds "candidate_vsigmoid_backward"
  candidate_vmul_5 : 32768 ≤ bounds "candidate_vmul_5"
  candidate_vmul_6 : 32768 ≤ bounds "candidate_vmul_6"
  candidate_vmul_7 : 32768 ≤ bounds "candidate_vmul_7"
  candidate_vsum_3 : 8192 ≤ bounds "candidate_vsum_3"
  candidate_vmm_1 : 67108864 ≤ bounds "candidate_vmm_1"
  candidate_vadd_3 : 67108864 ≤ bounds "candidate_vadd_3"
  candidate_vpow_2 : 8192 ≤ bounds "candidate_vpow_2"
  candidate_vmul_8 : 8192 ≤ bounds "candidate_vmul_8"
  candidate_vmul_9 : 8192 ≤ bounds "candidate_vmul_9"
  candidate_vdiv : 67108864 ≤ bounds "candidate_vdiv"
  candidate_vpow_3 : 67108864 ≤ bounds "candidate_vpow_3"
  candidate_vmul_10 : 67108864 ≤ bounds "candidate_vmul_10"
  candidate_vmul_11 : 67108864 ≤ bounds "candidate_vmul_11"
  candidate_vadd_4 : 67108864 ≤ bounds "candidate_vadd_4"
  candidate_vto_copy_3 : 67108864 ≤ bounds "candidate_vto_copy_3"
def active0 : List RegionPair := [⟨"input0","input0",67108864⟩, ⟨"input1","input1",32768⟩, ⟨"input2","input2",1⟩, ⟨"input3","input3",4⟩, ⟨"input4","input4",16777216⟩]

def writes0 : List RegionPair := []

theorem active_initial (s : State Word) : ReadsAgree active0 s s := by
  intro p included
  simp [active0] at included
  rcases included with h|h|h|h|h <;> subst p <;> intro i _ <;> rfl

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadDx
