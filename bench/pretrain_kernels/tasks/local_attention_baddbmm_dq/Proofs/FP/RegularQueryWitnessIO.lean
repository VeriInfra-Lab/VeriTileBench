import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreCapacity
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularUniformWords
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreInputs
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dq
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 zero16 one16)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 15000000

namespace FPWitness

def vals : (IO.FP.io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i))))
  · exact fun _=>value16 qUniform
  · exact fun _=>value16 kUniform
  · exact fun _=>value16 one16
  · exact fun j=>value16 (regularGradInput RegularUniform.seed.val j.1.val)

theorem inputs : (IO.FP.io Carrier).InputCells vals (uniformGradState RegularUniform.seed.val) := by
  intro i j _
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change (uniformGradState RegularUniform.seed.val).mem "input3" (TileShape.linearIndex [524288] j) =
      Cell.mk .bf16 (value16 (regularGradInput RegularUniform.seed.val j.1.val))
    simp [uniformGradState,regularGradState,TileShape.linearIndex,TileShape.product]

theorem distinct :
    Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord)) ≠
      Cell.mk .bf16 (value16 zero16) := by
  intro equal
  have words := congrArg (fun c : Cell Carrier => (c.read .bf16).1) equal
  exact (show FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord ≠ zero16 by decide +kernel) words

theorem input_bound (i : Fin (IO.FP.io Carrier).inputs.length)
    (j : TileIndex ((IO.FP.io Carrier).inputs[i]).shape) :
    (IO.FP.io Carrier).read i vals j < (regularDerivativeBounds Bool.false) (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "input0"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "input0" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.false) "input1"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.false) "input1" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.false) "input2"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.false) "input2" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "input3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "input3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < (regularDerivativeBounds Bool.false) (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "out"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "out" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem scratch_bound (x : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[x]).shape) :
    (IO.FP.io Carrier).scratchWrite x vals j < (regularDerivativeBounds Bool.false) (IO.FP.io Carrier).scratch[x].buf := by
  fin_cases x
  · change TileShape.linearIndex [16384] j < (regularDerivativeBounds Bool.false) "vtriu"
    have cap : 16384 ≤ (regularDerivativeBounds Bool.false) "vtriu" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j < 16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [32768] j < (regularDerivativeBounds Bool.false) "vmasked_fill"
    have cap : 32768 ≤ (regularDerivativeBounds Bool.false) "vmasked_fill" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j < 32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vbmm"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vbmm" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vmul"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vmul" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vadd"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vadd" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vto_copy"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vsoftmax"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vsoftmax" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vbmm_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vbmm_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vto_copy_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vsoftmax_backward_data"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vsoftmax_backward_data" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vto_copy_3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vmul_1"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "vbmm_3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "vbmm_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vbaddbmm"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vbaddbmm" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vto_copy"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [16384] j < (regularDerivativeBounds Bool.false) "candidate_vtriu"
    have cap : 16384 ≤ (regularDerivativeBounds Bool.false) "candidate_vtriu" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j < 16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vmasked_fill"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vmasked_fill" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vsoftmax"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vsoftmax" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vbmm_1"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vbmm_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vto_copy_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vsoftmax_backward_data"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vsoftmax_backward_data" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vmasked_fill_1"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vmasked_fill_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vto_copy_3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vbmm_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vbmm_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.false) "candidate_vmul"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.false) "candidate_vmul" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem in_bounds : (IO.FP.io Carrier).InBounds ((regularDerivativeBounds Bool.false)) vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun x j _=>scratch_bound x j⟩
  intro r absent
  change r ∉ (["input0", "input1", "input2", "input3", "out", "vtriu", "vmasked_fill", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vbmm_2", "vto_copy_2", "vsoftmax_backward_data", "vto_copy_3", "vmul_1", "vbmm_3", "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vtriu", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vbmm_1", "candidate_vto_copy_2", "candidate_vsoftmax_backward_data", "candidate_vmasked_fill_1", "candidate_vto_copy_3", "candidate_vbmm_2", "candidate_vmul"] : List RegionName) at absent
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩ := absent
  by_cases h : r="vsum_1" ∨ r="candidate_vsum_1"
  · simp [regularDerivativeBounds,h]
  · simp [regularDerivativeBounds,regularGradBounds,List.mem_cons,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h]


#axiomsClean inputs
#axiomsClean in_bounds
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dq
