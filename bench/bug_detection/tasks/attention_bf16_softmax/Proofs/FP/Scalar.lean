import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Stages
import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Numerics
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.SelectedModel

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value32 value16 scaleWord zero16 zero32 inf32 zero_add_zero zero_sub_zero)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

theorem model_scale (rest : Algebra Carrier) :
    Generic.scale (model rest) (dotOracle rest) (dot_support rest)=value32 scaleWord :=
  VeriTile.Triton.FP.FiniteMaskAttention.selected_scale rest

theorem model_cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (x : Carrier) :
    (model rest).cast p d d x=x := VeriTile.Triton.FP.FiniteMaskAttention.cast_same rest p d x

theorem narrow_real (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (value32 a)=value16 (FP.cast .bf16 .ieeeValue a) := rfl
theorem narrow_dot (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .fp32) :
    (model rest).cast p .fp32 .bf16 (value32 a)=value16 (FP.cast .bf16 .ieeeValue a) := rfl
theorem widen_bf (rest : Algebra Carrier) (p : Option ComputeDType) (a : FP.Value .bf16) :
    (model rest).cast p .bf16 .real (value16 a)=value32 (FP.cast .fp32 .ieeeValue a) := rfl
theorem mul_bf (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .bf16) :
    (model rest).binary p .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
theorem add_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .add (value32 a) (value32 b)=value32 (FP.add .ieeeValue a b) := rfl
theorem sub_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .sub (value32 a) (value32 b)=value32 (FP.sub .ieeeValue a b) := rfl
theorem div_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .div (value32 a) (value32 b)=value32 (FP.div .ieeeValue a b) := rfl
theorem sub_bf (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .bf16) :
    (model rest).binary p .bf16 .sub (value16 a) (value16 b)=value16 (FP.sub .ieeeValue a b) := rfl
theorem neg_inf_model (rest : Algebra Carrier) :
    (model rest).negInf=value32 inf32 := rfl

def rawScore (col : Nat) := if col=0 then negativeFive32 else zero32
def scaledWord (input : FP.Value .fp32) :=
  FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue input) (FP.cast .bf16 .ieeeValue scaleWord)

theorem scored_low : FP.cast .fp32 .ieeeValue
    (FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue negativeFive32) (FP.cast .bf16 .ieeeValue scaleWord))=lowScore := by
  decide +kernel
theorem scored_zero : FP.cast .fp32 .ieeeValue
    (FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue zero32) (FP.cast .bf16 .ieeeValue scaleWord))=zero32 := by
  decide +kernel
theorem round_low : FP.cast .bf16 .ieeeValue lowScore=FP.Value.ofBits .bf16 0xbee2 := by decide +kernel
theorem cast_low_exp : FP.cast .bf16 .ieeeValue lowExp=FP.Value.ofBits .bf16 0x3f25 := by decide +kernel
theorem narrow_inf : FP.cast .bf16 .ieeeValue inf32=negInf16 := by decide +kernel
theorem widen_inf : FP.cast .fp32 .ieeeValue negInf16=inf32 := by decide +kernel
theorem low_add_zero : FP.add .ieeeValue lowScore zero32=lowScore := by decide +kernel
theorem zero_add_mask : FP.add .ieeeValue zero32 originalMask=originalMask := by decide +kernel

theorem model_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0=value32 zero32 := VeriTile.Triton.FP.FiniteMaskAttention.literal_zero rest p

theorem model_mask (rest : Algebra Carrier) :
    (model rest).literal (some .fp32) .real (-338953138925153547590470800371487866880.0)=
      value32 originalMask := VeriTile.Triton.FP.FiniteMaskAttention.literal_original rest

theorem score_left (rest : Algebra Carrier) (col : Nat) :
    Generic.maskedScore (model rest) Bool.false (1<col) (value32 (rawScore col)) (value32 scaleWord)
    = value32 (scoreOriginal col) := by
  by_cases z : col=0
  · subst col
    simp only [Generic.maskedScore,rawScore,scoreOriginal,firstSecond,Bool.false_eq_true,if_false,
      if_true, model_cast_same,narrow_dot,narrow_real,mul_bf,widen_bf,
      show ¬ (1:Nat)<0 by decide,model_zero,
      add_real,scored_low,low_add_zero]
  · by_cases o : col=1
    · subst col
      simp only [Generic.maskedScore,rawScore,scoreOriginal,firstSecond,Bool.false_eq_true,if_false,
        if_true,model_cast_same,narrow_dot,narrow_real,mul_bf,widen_bf,
        show (1:Nat)≠0 by decide,show ¬ (1:Nat)<1 by decide,model_zero,
        add_real,scored_zero,zero_add_zero]
    · have large : 1<col := by omega
      simp only [Generic.maskedScore,rawScore,scoreOriginal,firstSecond,Bool.false_eq_true,if_false,
        if_pos large,if_neg z,if_neg o,model_cast_same,narrow_dot,narrow_real,mul_bf,widen_bf,
        model_mask,add_real,scored_zero,zero_add_mask]

theorem exp_left (rest : Algebra Carrier) (col : Nat) :
    (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (scoreOriginal col)) (value32 zero32)) =
      value32 (expOriginal col) := by
  have low : FP.sub .ieeeValue lowScore zero32=lowScore := by decide +kernel
  have min : FP.sub .ieeeValue originalMask zero32=originalMask := by decide +kernel
  by_cases z : col=0
  · simpa only [scoreOriginal,expOriginal,firstSecond,if_pos z,sub_real,low] using exp_low rest (some .fp32)
  · by_cases o : col=1
    · simpa only [scoreOriginal,expOriginal,firstSecond,if_neg z,if_pos o,sub_real,zero_sub_zero] using exp_zero_model rest
    · simpa only [scoreOriginal,expOriginal,firstSecond,if_neg z,if_neg o,sub_real,min] using exp_mask_model rest

theorem narrow_scaled_low :
    FP.cast .bf16 .ieeeValue (FP.cast .fp32 .ieeeValue (scaledWord negativeFive32)) =
      FP.Value.ofBits .bf16 0xbee2 := by decide +kernel

theorem narrow_scaled_zero :
    FP.cast .bf16 .ieeeValue (FP.cast .fp32 .ieeeValue (scaledWord zero32)) = zero16 := by decide +kernel

theorem score_right (rest : Algebra Carrier) (col : Nat) :
    (model rest).cast none .real .bf16
      (if 1<col then (model rest).negInf else
        (model rest).cast (some .fp32) .bf16 .real
          ((model rest).cast none .bf16 .bf16 ((model rest).binary (some .fp32) .bf16 .mul
            ((model rest).cast none .fp32 .bf16 (value32 (rawScore col)))
            ((model rest).cast (some .fp32) .real .bf16 (value32 scaleWord))))) =
      value16 (scoreCandidate col) := by
  by_cases z : col=0
  · subst col
    simp only [scoreCandidate,firstSecond,if_true,show ¬ (1:Nat)<0 by decide,if_false,
      rawScore,model_cast_same,narrow_dot,narrow_real,mul_bf,widen_bf]
    exact congrArg value16 narrow_scaled_low
  · by_cases o : col=1
    · subst col
      simp only [scoreCandidate,firstSecond,if_true,show ¬ (1:Nat)<1 by decide,if_false,
        rawScore,show (1:Nat)≠0 by decide,model_cast_same,narrow_dot,narrow_real,mul_bf,widen_bf]
      exact congrArg value16 narrow_scaled_zero
    · have large : 1<col := by omega
      simp only [scoreCandidate,firstSecond,if_neg z,if_neg o,if_pos large,neg_inf_model,narrow_real,narrow_inf]

theorem centered_bf_low :
    FP.cast .fp32 .ieeeValue (FP.sub .ieeeValue (FP.Value.ofBits .bf16 0xbee2) zero16)=lowScore :=
  by decide +kernel
theorem centered_bf_zero : FP.cast .fp32 .ieeeValue (FP.sub .ieeeValue zero16 zero16)=zero32 :=
  by decide +kernel
theorem centered_bf_inf : FP.cast .fp32 .ieeeValue (FP.sub .ieeeValue negInf16 zero16)=inf32 :=
  by decide +kernel

theorem exp_right (rest : Algebra Carrier) (col : Nat) :
    (model rest).cast none .real .bf16 ((model rest).unary (some .fp32) .exp
      ((model rest).cast (some .fp32) .bf16 .real
        ((model rest).cast none .bf16 .bf16 ((model rest).binary (some .fp32) .bf16 .sub
          (value16 (scoreCandidate col)) (value16 zero16))))) =
      value16 (expCandidate col) := by
  by_cases z : col=0
  · simp only [scoreCandidate,expCandidate,firstSecond,if_pos z,model_cast_same,sub_bf,widen_bf,
      centered_bf_low,exp_low,narrow_real,cast_low_exp]
  · by_cases o : col=1
    · simp only [scoreCandidate,expCandidate,firstSecond,if_neg z,if_pos o,model_cast_same,sub_bf,widen_bf,
        centered_bf_zero,exp_zero_model,narrow_real,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.narrow_one]
    · simp only [scoreCandidate,expCandidate,firstSecond,if_neg z,if_neg o,model_cast_same,sub_bf,widen_bf,
        centered_bf_inf,exp_inf_model,narrow_real,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.narrow_zero]

#axiomsClean model_scale
#axiomsClean score_left
#axiomsClean exp_left
#axiomsClean score_right
#axiomsClean exp_right
end
end VeriTile.Triton.FP.BF16AttentionSoftmax
