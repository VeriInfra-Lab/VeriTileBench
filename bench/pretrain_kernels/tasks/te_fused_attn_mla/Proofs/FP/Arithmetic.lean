import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.DotBase
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.BaddbmmMask (dotOffset)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000

abbrev inf16 := FP.Value.infinity .bf16 Bool.false

theorem first_address (j : Fin 128) :
    j.val / 65536 % 2 * 65536 + j.val / 16384 % 4 * 16384 +
      j.val / 128 % 128 * 128 + j.val % 128 = j.val := by
  have hj:=j.isLt
  omega
theorem first_mask_address (j : Fin 128) :
    j.val / 65536 % 2 * 16384 + j.val / 128 % 128 * 128 + j.val % 128 = j.val := by
  have hj:=j.isLt
  omega
theorem first_triangle_address (j : Fin 128) :
    j.val / 128 % 128 * 128 + j.val % 128 = j.val := by
  have hj:=j.isLt
  omega
theorem first_k_address (j : Fin 196608) :
    j.val / 98304 % 2 * 98304 + j.val / 24576 % 4 * 24576 +
      j.val / 192 % 128 * 192 + j.val % 192 = j.val := by
  have hj:=j.isLt
  omega
theorem first_q_address (j : Fin 192) :
    j.val / 98304 % 2 * 98304 + j.val / 24576 % 4 * 24576 +
      j.val / 192 % 128 * 192 + j.val % 192 = j.val := by
  have hj:=j.isLt
  omega
theorem original_triangle_word (j : Fin 128) :
    decide (j.val % 128 ≥ j.val / 128 % 128 + 1)=decide (j.val≠0) := by
  by_cases zero : j.val = 0
  · simp [zero]
  · have hj := j.isLt
    have positive : j.val % 128 ≥ j.val / 128 % 128 + 1 := by omega
    simp [zero,positive]
theorem candidate_triangle_word (j : Fin 128) :
    decide ((j.val : Int) % 128 > (j.val : Int) / 128 % 128)=decide (j.val≠0) := by
  by_cases zero : j.val = 0
  · simp [zero]
  · have hj := j.isLt
    have positive : (j.val : Int) % 128 > (j.val : Int) / 128 % 128 := by omega
    simp [zero,positive]

theorem cast_widen (rest : Algebra Carrier) (x : FP.Value .bf16) :
    (selected rest).cast (some .fp32) .bf16 .real (value16 x)=value32 (FP.cast .fp32 .ieeeValue x) := rfl
theorem cast_narrow (rest : Algebra Carrier) (x : FP.Value .fp32) :
    (selected rest).cast none .real .bf16 (value32 x)=value16 (FP.cast .bf16 .ieeeValue x) := rfl
theorem stored_original_scale (rest : Algebra Carrier) :
    (selected rest).cast none .bf16 .bf16
      ((selected rest).binary none .bf16 .mul (value16 inf16)
        ((selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.07216878364870323)))=
      value16 inf16 := by
  rw [scale_constant]
  exact congrArg value16 old_score_word.2.2.1

theorem mask_bf16 (rest : Algebra Carrier) (m : Bool) :
    (selected rest).cast none .bf16 .bf16 (if m then
        (selected rest).cast none .real .bf16
          ((selected rest).literal none .real (-338953138925153547590470800371487866880.0))
      else (selected rest).cast none .real .bf16 ((selected rest).literal none .real 0.0)) =
      value16 (if m then finiteMask16 else zero16) := by
  have decimal : (0.0 : ℝ) = 0 := by norm_num
  cases m
  · simp only [Bool.false_eq_true,if_false,decimal,zero_constant]
    exact congrArg value16 narrow_zero
  · simp only [if_true,mask_constant]
    change value16 (FP.cast .bf16 .ieeeValue (FP.Value.ofBits .fp32 0xff7f0000))=value16 finiteMask16
    exact congrArg value16 (by decide +kernel)

theorem stored_original_add (rest : Algebra Carrier) (m : Bool) :
    (selected rest).cast none .bf16 .bf16
      ((selected rest).binary none .bf16 .add (value16 inf16)
        (value16 (if m then finiteMask16 else zero16)))=value16 inf16 := by
  cases m
  · exact congrArg value16 old_score_word.2.2.2.2
  · exact congrArg value16 old_score_word.2.2.2.1

theorem stored_candidate_scale (rest : Algebra Carrier) :
    (selected rest).cast (some .fp32) .real .real
      ((selected rest).binary (some .fp32) .real .mul (value32 largeSum)
        ((selected rest).literal (some .fp32) .real 0.07216878364870323))=value32 score32 := by
  rw [scale_constant]
  rfl

theorem filled_candidate (rest : Algebra Carrier) (j : Nat) :
    (selected rest).cast (some .fp32) .real .real
      (if decide (j≠0) then (selected rest).negInf
        else value32 score32)=value32 (maskedWord j) := by
  by_cases zero : j=0
  · simp [zero,maskedWord]
    rfl
  · simp [zero,maskedWord]
    rfl

theorem first_offset (j : Fin 128) : dotOffset 0 ((0 : Fin 128),j,PUnit.unit)=j.val := by
  simp [dotOffset]

theorem zero_offset : dotOffset 0 ((0 : Fin 128),(0 : Fin 128),PUnit.unit)=0 := rfl

#axiomsClean mask_bf16
#axiomsClean stored_original_scale
#axiomsClean stored_original_add
#axiomsClean stored_candidate_scale
#axiomsClean filled_candidate
end
end VeriTile.Triton.FP.TEMlaPair.Forward
