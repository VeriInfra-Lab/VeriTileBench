import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreCapacity
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreInputs
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularUniformWords
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.IO
import VeriTile.Triton.Float.InputBindingIO

namespace VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dk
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
    Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)) ≠
      Cell.mk .bf16 (value16 zero16) := by
  intro equal
  have words := congrArg (fun c : Cell Carrier => (c.read .bf16).1) equal
  exact (show FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord ≠ zero16 by decide +kernel) words

theorem input_bound (i : Fin (IO.FP.io Carrier).inputs.length)
    (j : TileIndex ((IO.FP.io Carrier).inputs[i]).shape) :
    (IO.FP.io Carrier).read i vals j < (regularDerivativeBounds Bool.true) (IO.FP.io Carrier).inputs[i].buf := by
  fin_cases i
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "input0"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "input0" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.true) "input1"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.true) "input1" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.true) "input2"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.true) "input2" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "input3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "input3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem output_bound (o : Fin (IO.FP.io Carrier).outputs.length)
    (j : TileIndex ((IO.FP.io Carrier).outputs[o]).shape) :
    (IO.FP.io Carrier).write o vals j < (regularDerivativeBounds Bool.true) (IO.FP.io Carrier).outputs[o].buf := by
  fin_cases o
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.true) "out"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.true) "out" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem scratch_bound (x : Fin (IO.FP.io Carrier).scratch.length)
    (j : TileIndex ((IO.FP.io Carrier).scratch[x]).shape) :
    (IO.FP.io Carrier).scratchWrite x vals j < (regularDerivativeBounds Bool.true) (IO.FP.io Carrier).scratch[x].buf := by
  fin_cases x
  · change TileShape.linearIndex [16384] j < (regularDerivativeBounds Bool.true) "vtriu"
    have cap : 16384 ≤ (regularDerivativeBounds Bool.true) "vtriu" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j < 16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [32768] j < (regularDerivativeBounds Bool.true) "vmasked_fill"
    have cap : 32768 ≤ (regularDerivativeBounds Bool.true) "vmasked_fill" := by decide +kernel
    exact (show TileShape.linearIndex [32768] j < 32768 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vbmm"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vbmm" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vmul"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vmul" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vadd"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vadd" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vto_copy"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vsoftmax"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vsoftmax" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vbmm_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vbmm_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vto_copy_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vsoftmax_backward_data"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vsoftmax_backward_data" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vto_copy_3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vmul_1"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vmul_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "vbmm_3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "vbmm_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.true) "vsum_1"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.true) "vsum_1" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vbaddbmm"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vbaddbmm" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vto_copy"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vto_copy" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [16384] j < (regularDerivativeBounds Bool.true) "candidate_vtriu"
    have cap : 16384 ≤ (regularDerivativeBounds Bool.true) "candidate_vtriu" := by decide +kernel
    exact (show TileShape.linearIndex [16384] j < 16384 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vmasked_fill"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vmasked_fill" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vsoftmax"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vsoftmax" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vbmm_1"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vbmm_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vto_copy_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vto_copy_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vsoftmax_backward_data"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vsoftmax_backward_data" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vmasked_fill_1"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vmasked_fill_1" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vto_copy_3"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vto_copy_3" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vbmm_2"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vbmm_2" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [524288] j < (regularDerivativeBounds Bool.true) "candidate_vmul"
    have cap : 524288 ≤ (regularDerivativeBounds Bool.true) "candidate_vmul" := by decide +kernel
    exact (show TileShape.linearIndex [524288] j < 524288 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap
  · change TileShape.linearIndex [262144] j < (regularDerivativeBounds Bool.true) "candidate_vsum_1"
    have cap : 262144 ≤ (regularDerivativeBounds Bool.true) "candidate_vsum_1" := by decide +kernel
    exact (show TileShape.linearIndex [262144] j < 262144 by
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero] using j.1.isLt).trans_le cap


theorem in_bounds : (IO.FP.io Carrier).InBounds ((regularDerivativeBounds Bool.true)) vals := by
  refine ⟨?_,fun i j _=>input_bound i j,fun o j _=>output_bound o j,fun x j _=>scratch_bound x j⟩
  intro r absent
  change r ∉ (["input0", "input1", "input2", "input3", "out", "vtriu", "vmasked_fill", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vbmm_2", "vto_copy_2", "vsoftmax_backward_data", "vto_copy_3", "vmul_1", "vbmm_3", "vsum_1", "candidate_vbaddbmm", "candidate_vto_copy", "candidate_vtriu", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vbmm_1", "candidate_vto_copy_2", "candidate_vsoftmax_backward_data", "candidate_vmasked_fill_1", "candidate_vto_copy_3", "candidate_vbmm_2", "candidate_vmul", "candidate_vsum_1"] : List RegionName) at absent
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31⟩ := absent
  simp [regularDerivativeBounds,regularGradBounds,List.mem_cons,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31]


#axiomsClean inputs
#axiomsClean in_bounds
end FPWitness

end
end VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dk
