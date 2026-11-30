import bench.pretrain_kernels.tasks.local_fused_hc_pre_y_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000


structure Capacities (bounds : RegionName→Nat) : Prop where
  input0 : 67108864 ≤ bounds "input0"
  input1 : 65536 ≤ bounds "input1"
  input2 : 2 ≤ bounds "input2"
  input3 : 8 ≤ bounds "input3"
  out : 16777216 ≤ bounds "out"
  vto_copy : 67108864 ≤ bounds "vto_copy"
  vpow_1 : 67108864 ≤ bounds "vpow_1"
  vmean : 8192 ≤ bounds "vmean"
  vadd : 8192 ≤ bounds "vadd"
  vrsqrt : 8192 ≤ bounds "vrsqrt"
  vmm : 65536 ≤ bounds "vmm"
  vmul : 65536 ≤ bounds "vmul"
  vmul_1 : 32768 ≤ bounds "vmul_1"
  vadd_1 : 32768 ≤ bounds "vadd_1"
  vsigmoid : 32768 ≤ bounds "vsigmoid"
  vadd_2 : 32768 ≤ bounds "vadd_2"
  vmul_4 : 67108864 ≤ bounds "vmul_4"
  vsum_1 : 16777216 ≤ bounds "vsum_1"
  vto_copy_1 : 16777216 ≤ bounds "vto_copy_1"
  candidate_vto_copy : 67108864 ≤ bounds "candidate_vto_copy"
  candidate_vpow_1 : 67108864 ≤ bounds "candidate_vpow_1"
  candidate_vmean : 8192 ≤ bounds "candidate_vmean"
  candidate_vadd : 8192 ≤ bounds "candidate_vadd"
  candidate_vrsqrt : 8192 ≤ bounds "candidate_vrsqrt"
  candidate_vmm : 65536 ≤ bounds "candidate_vmm"
  candidate_vmul : 65536 ≤ bounds "candidate_vmul"
  candidate_vmul_1 : 32768 ≤ bounds "candidate_vmul_1"
  candidate_vadd_1 : 32768 ≤ bounds "candidate_vadd_1"
  candidate_vsigmoid : 32768 ≤ bounds "candidate_vsigmoid"
  candidate_vadd_2 : 32768 ≤ bounds "candidate_vadd_2"
  candidate_vmul_4 : 67108864 ≤ bounds "candidate_vmul_4"
  candidate_vsum_1 : 16777216 ≤ bounds "candidate_vsum_1"
  candidate_vto_copy_1 : 16777216 ≤ bounds "candidate_vto_copy_1"
def active0 : List RegionPair := [⟨"input0","input0",67108864⟩, ⟨"input1","input1",65536⟩, ⟨"input2","input2",2⟩, ⟨"input3","input3",8⟩]

def writes0 : List RegionPair := []

theorem active_initial (s : State Word) : ReadsAgree active0 s s := by
  intro p included
  simp [active0] at included
  rcases included with h|h|h|h <;> subst p <;> intro i _ <;> rfl

end
end VeriTile.Triton.FP.FA4NativeNorm.HCPreYFwd
