import bench.pretrain_kernels.tasks.local_fused_hc_pre_dx_hc8.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000


structure Capacities (bounds : RegionName→Nat) : Prop where
  input0 : 134217728 ≤ bounds "input0"
  input1 : 262144 ≤ bounds "input1"
  input2 : 2 ≤ bounds "input2"
  input3 : 16 ≤ bounds "input3"
  input4 : 16777216 ≤ bounds "input4"
  input5 : 65536 ≤ bounds "input5"
  out : 134217728 ≤ bounds "out"
  vto_copy : 134217728 ≤ bounds "vto_copy"
  vpow_1 : 134217728 ≤ bounds "vpow_1"
  vmean : 8192 ≤ bounds "vmean"
  vadd : 8192 ≤ bounds "vadd"
  vrsqrt : 8192 ≤ bounds "vrsqrt"
  vmm : 131072 ≤ bounds "vmm"
  vmul : 131072 ≤ bounds "vmul"
  vmul_1 : 65536 ≤ bounds "vmul_1"
  vadd_1 : 65536 ≤ bounds "vadd_1"
  vsigmoid : 65536 ≤ bounds "vsigmoid"
  vadd_2 : 65536 ≤ bounds "vadd_2"
  vmul_2 : 65536 ≤ bounds "vmul_2"
  vadd_3 : 65536 ≤ bounds "vadd_3"
  vsigmoid_1 : 65536 ≤ bounds "vsigmoid_1"
  vto_copy_2 : 16777216 ≤ bounds "vto_copy_2"
  vmul_5 : 134217728 ≤ bounds "vmul_5"
  vmul_6 : 134217728 ≤ bounds "vmul_6"
  vsum_2 : 65536 ≤ bounds "vsum_2"
  vmul_7 : 65536 ≤ bounds "vmul_7"
  vsigmoid_backward : 65536 ≤ bounds "vsigmoid_backward"
  vmul_8 : 65536 ≤ bounds "vmul_8"
  vslice_backward : 131072 ≤ bounds "vslice_backward"
  vsigmoid_backward_1 : 65536 ≤ bounds "vsigmoid_backward_1"
  vmul_9 : 65536 ≤ bounds "vmul_9"
  vslice_backward_1 : 131072 ≤ bounds "vslice_backward_1"
  vadd_5 : 131072 ≤ bounds "vadd_5"
  vmul_10 : 131072 ≤ bounds "vmul_10"
  vmul_11 : 131072 ≤ bounds "vmul_11"
  vsum_3 : 8192 ≤ bounds "vsum_3"
  vmm_1 : 134217728 ≤ bounds "vmm_1"
  vadd_6 : 134217728 ≤ bounds "vadd_6"
  vpow_2 : 8192 ≤ bounds "vpow_2"
  vmul_12 : 8192 ≤ bounds "vmul_12"
  vmul_13 : 8192 ≤ bounds "vmul_13"
  vdiv : 134217728 ≤ bounds "vdiv"
  vpow_3 : 134217728 ≤ bounds "vpow_3"
  vmul_14 : 134217728 ≤ bounds "vmul_14"
  vmul_15 : 134217728 ≤ bounds "vmul_15"
  vadd_7 : 134217728 ≤ bounds "vadd_7"
  vto_copy_3 : 134217728 ≤ bounds "vto_copy_3"
  candidate_vto_copy : 134217728 ≤ bounds "candidate_vto_copy"
  candidate_vpow_1 : 134217728 ≤ bounds "candidate_vpow_1"
  candidate_vmean : 8192 ≤ bounds "candidate_vmean"
  candidate_vadd : 8192 ≤ bounds "candidate_vadd"
  candidate_vrsqrt : 8192 ≤ bounds "candidate_vrsqrt"
  candidate_vmm : 131072 ≤ bounds "candidate_vmm"
  candidate_vmul : 131072 ≤ bounds "candidate_vmul"
  candidate_vmul_1 : 65536 ≤ bounds "candidate_vmul_1"
  candidate_vadd_1 : 65536 ≤ bounds "candidate_vadd_1"
  candidate_vsigmoid : 65536 ≤ bounds "candidate_vsigmoid"
  candidate_vadd_2 : 65536 ≤ bounds "candidate_vadd_2"
  candidate_vmul_2 : 65536 ≤ bounds "candidate_vmul_2"
  candidate_vadd_3 : 65536 ≤ bounds "candidate_vadd_3"
  candidate_vsigmoid_1 : 65536 ≤ bounds "candidate_vsigmoid_1"
  candidate_vto_copy_2 : 16777216 ≤ bounds "candidate_vto_copy_2"
  candidate_vmul_5 : 134217728 ≤ bounds "candidate_vmul_5"
  candidate_vmul_6 : 134217728 ≤ bounds "candidate_vmul_6"
  candidate_vsum_2 : 65536 ≤ bounds "candidate_vsum_2"
  candidate_vmul_7 : 65536 ≤ bounds "candidate_vmul_7"
  candidate_vsigmoid_backward : 65536 ≤ bounds "candidate_vsigmoid_backward"
  candidate_vmul_8 : 65536 ≤ bounds "candidate_vmul_8"
  candidate_vslice_backward : 131072 ≤ bounds "candidate_vslice_backward"
  candidate_vsigmoid_backward_1 : 65536 ≤ bounds "candidate_vsigmoid_backward_1"
  candidate_vmul_9 : 65536 ≤ bounds "candidate_vmul_9"
  candidate_vslice_backward_1 : 131072 ≤ bounds "candidate_vslice_backward_1"
  candidate_vadd_5 : 131072 ≤ bounds "candidate_vadd_5"
  candidate_vmul_10 : 131072 ≤ bounds "candidate_vmul_10"
  candidate_vmul_11 : 131072 ≤ bounds "candidate_vmul_11"
  candidate_vsum_3 : 8192 ≤ bounds "candidate_vsum_3"
  candidate_vmm_1 : 134217728 ≤ bounds "candidate_vmm_1"
  candidate_vadd_6 : 134217728 ≤ bounds "candidate_vadd_6"
  candidate_vpow_2 : 8192 ≤ bounds "candidate_vpow_2"
  candidate_vmul_12 : 8192 ≤ bounds "candidate_vmul_12"
  candidate_vmul_13 : 8192 ≤ bounds "candidate_vmul_13"
  candidate_vdiv : 134217728 ≤ bounds "candidate_vdiv"
  candidate_vpow_3 : 134217728 ≤ bounds "candidate_vpow_3"
  candidate_vmul_14 : 134217728 ≤ bounds "candidate_vmul_14"
  candidate_vmul_15 : 134217728 ≤ bounds "candidate_vmul_15"
  candidate_vadd_7 : 134217728 ≤ bounds "candidate_vadd_7"
  candidate_vto_copy_3 : 134217728 ≤ bounds "candidate_vto_copy_3"
def active0 : List RegionPair := [⟨"input0","input0",134217728⟩, ⟨"input1","input1",262144⟩, ⟨"input2","input2",2⟩, ⟨"input3","input3",16⟩, ⟨"input4","input4",16777216⟩, ⟨"input5","input5",65536⟩]

def writes0 : List RegionPair := []

theorem active_initial (s : State Word) : ReadsAgree active0 s s := by
  intro p included
  simp [active0] at included
  rcases included with h|h|h|h|h|h <;> subst p <;> intro i _ <;> rfl

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreDxHc8
