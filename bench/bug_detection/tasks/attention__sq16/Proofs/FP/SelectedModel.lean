import bench.bug_detection.tasks.attention__sq16.Proofs.FP.GenericReadback
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.Words

namespace VeriTile.Triton.FP.FiniteMaskAttention
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

def dotOracle (rest : Algebra Carrier) : Generic.DotOracle :=
  fun a b => VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values
    (dotScalar rest) .bf16 .bf16 [] a b

theorem dot_support (rest : Algebra Carrier) : Generic.DotSupport (model rest) (dotOracle rest) := by
  intro p m k n a b
  exact dot_supported rest p a b

theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (v : Carrier) :
    (model rest).cast p d d v=v := by
  cases d <;> rfl

theorem cast_fp32 (rest : Algebra Carrier) (p : Option ComputeDType) (v : FP.Value .fp32) :
    (model rest).cast p .fp32 .real (value32 v)=value32 v := rfl

theorem cast_to_bf (rest : Algebra Carrier) (p : Option ComputeDType) (v : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (value32 v)=value16 (FP.cast .bf16 .ieeeValue v) := rfl

theorem cast_dot_bf (rest : Algebra Carrier) (p : Option ComputeDType) (v : FP.Value .fp32) :
    (model rest).cast p .fp32 .bf16 (value32 v)=value16 (FP.cast .bf16 .ieeeValue v) := rfl

theorem cast_from_bf (rest : Algebra Carrier) (p : Option ComputeDType) (v : FP.Value .bf16) :
    (model rest).cast p .bf16 .real (value16 v)=value32 (FP.cast .fp32 .ieeeValue v) := rfl

theorem add_word (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .add (value32 a) (value32 b)=value32 (FP.add .ieeeValue a b) := rfl

theorem sub_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .sub (value32 a) (value32 b)=value32 (FP.sub .ieeeValue a b) := rfl

theorem mul_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .mul (value32 a) (value32 b)=value32 (FP.mul .ieeeValue a b) := rfl

theorem mul_word_bf (rest : Algebra Carrier) (a b : FP.Value .bf16) :
    (model rest).binary (some .fp32) .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl

theorem div_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .div (value32 a) (value32 b)=value32 (FP.div .ieeeValue a b) := rfl

theorem selected_scale (rest : Algebra Carrier) :
    Generic.scale (model rest) (dotOracle rest) (dot_support rest)=value32 scaleWord := by
  have large :
      (model rest).literal (some .fp32) .real 128 = (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal (some .fp32) .real 128 := by
    simp only [model,show (128:ℝ)≠(-10000.0:ℝ) by norm_num,
      show (128:ℝ)≠(-338953138925153547590470800371487866880.0:ℝ) by norm_num,if_false]
  have half :
      (model rest).literal (some .fp32) .real (-1/2) = (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).literal (some .fp32) .real (-1/2) := by
    simp only [model,show (-1/2:ℝ)≠(-10000.0:ℝ) by norm_num,
      show (-1/2:ℝ)≠(-338953138925153547590470800371487866880.0:ℝ) by norm_num,if_false]
  unfold Generic.scale
  rw [large,half,cast_same]
  have exp := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale_exact rest
  rw [VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.cast_real] at exp
  exact exp

theorem original_scaled :
    FP.cast .fp32 .ieeeValue
      (FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue dotWord) (FP.cast .bf16 .ieeeValue scaleWord)) =
        score32 := by decide +kernel

theorem candidate_scaled :
    FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (FP.mul .ieeeValue dotWord scaleWord)) =
      score32 := by decide +kernel

theorem original_masked : FP.add .ieeeValue score32 originalMask=originalMask := by decide +kernel
theorem original_unmasked : FP.add .ieeeValue score32 zero32=score32 := by decide +kernel

theorem score_formula (rest : Algebra Carrier) (fill : Bool) (blocked : Prop) [Decidable blocked] :
    Generic.maskedScore (model rest) fill blocked (value32 dotWord) (value32 scaleWord) =
      value32 (if blocked then fillValue fill else score32) := by
  cases fill <;> by_cases h : blocked
  · simp only [Generic.maskedScore, Bool.false_eq_true,if_false,if_pos h,cast_same,
      cast_dot_bf,cast_to_bf,mul_word_bf,cast_from_bf,original_scaled,literal_original,
      add_word,original_masked,fillValue]
  · simp only [Generic.maskedScore, Bool.false_eq_true,if_false,if_neg h,cast_same,
      cast_dot_bf,cast_to_bf,mul_word_bf,cast_from_bf,original_scaled,
      VeriTile.Triton.FP.FiniteMaskAttention.literal_zero,add_word,original_unmasked]
  · simp only [Generic.maskedScore,if_true,if_pos h,cast_same,literal_replacement,fillValue]
  · simp only [Generic.maskedScore,if_true,if_neg h,cast_same,cast_fp32,mul_word,cast_to_bf,cast_from_bf,
      candidate_scaled]

#axiomsClean dot_support
#axiomsClean selected_scale
#axiomsClean score_formula
end
end VeriTile.Triton.FP.FiniteMaskAttention
