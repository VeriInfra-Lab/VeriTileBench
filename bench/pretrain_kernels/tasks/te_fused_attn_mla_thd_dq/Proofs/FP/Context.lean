import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd_dq.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000


structure Capacities (bounds : RegionName→Nat) : Prop where
  input0 : 98304 ≤ bounds "input0"
  input1 : 98304 ≤ bounds "input1"
  input2 : 65536 ≤ bounds "input2"
  input3 : 65536 ≤ bounds "input3"
  out : 98304 ≤ bounds "out"
  vfill : 37 ≤ bounds "vfill"
  vslice_scatter : 128 ≤ bounds "vslice_scatter"
  vfill_1 : 27 ≤ bounds "vfill_1"
  vslice_scatter_1 : 128 ≤ bounds "vslice_scatter_1"
  vfill_2 : 27 ≤ bounds "vfill_2"
  vslice_scatter_2 : 128 ≤ bounds "vslice_scatter_2"
  vfill_3 : 37 ≤ bounds "vfill_3"
  vslice_scatter_3 : 128 ≤ bounds "vslice_scatter_3"
  veq : 16384 ≤ bounds "veq"
  vge : 16384 ≤ bounds "vge"
  vbitwise_and : 16384 ≤ bounds "vbitwise_and"
  vbitwise_not : 16384 ≤ bounds "vbitwise_not"
  vmasked_fill : 16384 ≤ bounds "vmasked_fill"
  vbmm : 65536 ≤ bounds "vbmm"
  vmul : 65536 ≤ bounds "vmul"
  vadd : 65536 ≤ bounds "vadd"
  vto_copy : 65536 ≤ bounds "vto_copy"
  vsoftmax : 65536 ≤ bounds "vsoftmax"
  vbmm_2 : 65536 ≤ bounds "vbmm_2"
  vto_copy_2 : 65536 ≤ bounds "vto_copy_2"
  vsoftmax_backward_data : 65536 ≤ bounds "vsoftmax_backward_data"
  vto_copy_3 : 65536 ≤ bounds "vto_copy_3"
  vmul_1 : 65536 ≤ bounds "vmul_1"
  vbmm_3 : 98304 ≤ bounds "vbmm_3"
  candidate_vfill : 37 ≤ bounds "candidate_vfill"
  candidate_vslice_scatter : 128 ≤ bounds "candidate_vslice_scatter"
  candidate_vfill_1 : 27 ≤ bounds "candidate_vfill_1"
  candidate_vslice_scatter_1 : 128 ≤ bounds "candidate_vslice_scatter_1"
  candidate_vfill_2 : 27 ≤ bounds "candidate_vfill_2"
  candidate_vslice_scatter_2 : 128 ≤ bounds "candidate_vslice_scatter_2"
  candidate_vfill_3 : 37 ≤ bounds "candidate_vfill_3"
  candidate_vslice_scatter_3 : 128 ≤ bounds "candidate_vslice_scatter_3"
  candidate_veq : 16384 ≤ bounds "candidate_veq"
  candidate_vge : 16384 ≤ bounds "candidate_vge"
  candidate_vbitwise_and : 16384 ≤ bounds "candidate_vbitwise_and"
  candidate_vbitwise_not : 16384 ≤ bounds "candidate_vbitwise_not"
  candidate_vmasked_fill : 16384 ≤ bounds "candidate_vmasked_fill"
  candidate_vbmm : 65536 ≤ bounds "candidate_vbmm"
  candidate_vmul : 65536 ≤ bounds "candidate_vmul"
  candidate_vadd : 65536 ≤ bounds "candidate_vadd"
  candidate_vto_copy : 65536 ≤ bounds "candidate_vto_copy"
  candidate_vsoftmax : 65536 ≤ bounds "candidate_vsoftmax"
  candidate_vbmm_2 : 65536 ≤ bounds "candidate_vbmm_2"
  candidate_vto_copy_2 : 65536 ≤ bounds "candidate_vto_copy_2"
  candidate_vsoftmax_backward_data : 65536 ≤ bounds "candidate_vsoftmax_backward_data"
  candidate_vto_copy_3 : 65536 ≤ bounds "candidate_vto_copy_3"
  candidate_vmul_1 : 65536 ≤ bounds "candidate_vmul_1"
  candidate_vbmm_3 : 98304 ≤ bounds "candidate_vbmm_3"
def active0 : List RegionPair := [⟨"input0","input0",98304⟩, ⟨"input1","input1",98304⟩, ⟨"input2","input2",65536⟩, ⟨"input3","input3",65536⟩]

def writes0 : List RegionPair := []

theorem active_initial (s : State Word) : ReadsAgree active0 s s := by
  intro p included
  simp [active0] at included
  rcases included with h|h|h|h <;> subst p <;> intro i _ <;> rfl

end
end VeriTile.Triton.FP.FA4NativeNorm.TEQueryGradient
