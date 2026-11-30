import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_thd.Proofs.FP.Source

namespace VeriTile.Triton.FP.FA4NativeNorm.TEForward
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
  out : 65536 ≤ bounds "out"
  vfill_8 : 37 ≤ bounds "vfill_8"
  vslice_scatter_8 : 128 ≤ bounds "vslice_scatter_8"
  vfill_9 : 27 ≤ bounds "vfill_9"
  vslice_scatter_9 : 128 ≤ bounds "vslice_scatter_9"
  vfill_10 : 27 ≤ bounds "vfill_10"
  vslice_scatter_10 : 128 ≤ bounds "vslice_scatter_10"
  vfill_11 : 37 ≤ bounds "vfill_11"
  vslice_scatter_11 : 128 ≤ bounds "vslice_scatter_11"
  veq_2 : 16384 ≤ bounds "veq_2"
  vge_2 : 16384 ≤ bounds "vge_2"
  vbitwise_and_2 : 16384 ≤ bounds "vbitwise_and_2"
  vbitwise_not_2 : 16384 ≤ bounds "vbitwise_not_2"
  vmasked_fill_2 : 16384 ≤ bounds "vmasked_fill_2"
  vbmm_4 : 65536 ≤ bounds "vbmm_4"
  vmul_2 : 65536 ≤ bounds "vmul_2"
  vadd_2 : 65536 ≤ bounds "vadd_2"
  vto_copy_4 : 65536 ≤ bounds "vto_copy_4"
  vsoftmax_2 : 65536 ≤ bounds "vsoftmax_2"
  vto_copy_5 : 65536 ≤ bounds "vto_copy_5"
  vbmm_5 : 65536 ≤ bounds "vbmm_5"
  candidate_vfill_8 : 37 ≤ bounds "candidate_vfill_8"
  candidate_vslice_scatter_8 : 128 ≤ bounds "candidate_vslice_scatter_8"
  candidate_vfill_9 : 27 ≤ bounds "candidate_vfill_9"
  candidate_vslice_scatter_9 : 128 ≤ bounds "candidate_vslice_scatter_9"
  candidate_vfill_10 : 27 ≤ bounds "candidate_vfill_10"
  candidate_vslice_scatter_10 : 128 ≤ bounds "candidate_vslice_scatter_10"
  candidate_vfill_11 : 37 ≤ bounds "candidate_vfill_11"
  candidate_vslice_scatter_11 : 128 ≤ bounds "candidate_vslice_scatter_11"
  candidate_veq_2 : 16384 ≤ bounds "candidate_veq_2"
  candidate_vge_2 : 16384 ≤ bounds "candidate_vge_2"
  candidate_vbitwise_and_2 : 16384 ≤ bounds "candidate_vbitwise_and_2"
  candidate_vbitwise_not_2 : 16384 ≤ bounds "candidate_vbitwise_not_2"
  candidate_vmasked_fill_2 : 16384 ≤ bounds "candidate_vmasked_fill_2"
  candidate_vbmm_4 : 65536 ≤ bounds "candidate_vbmm_4"
  candidate_vmul_2 : 65536 ≤ bounds "candidate_vmul_2"
  candidate_vadd_2 : 65536 ≤ bounds "candidate_vadd_2"
  candidate_vto_copy_4 : 65536 ≤ bounds "candidate_vto_copy_4"
  candidate_vsoftmax_2 : 65536 ≤ bounds "candidate_vsoftmax_2"
  candidate_vto_copy_5 : 65536 ≤ bounds "candidate_vto_copy_5"
  candidate_vbmm_5 : 65536 ≤ bounds "candidate_vbmm_5"
def active0 : List RegionPair := [⟨"input0","input0",98304⟩, ⟨"input1","input1",98304⟩, ⟨"input2","input2",65536⟩]

def writes0 : List RegionPair := []

theorem active_initial (s : State Word) : ReadsAgree active0 s s := by
  intro p included
  simp [active0] at included
  rcases included with h|h|h <;> subst p <;> intro i _ <;> rfl

end
end VeriTile.Triton.FP.FA4NativeNorm.TEForward
