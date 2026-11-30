import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Graph
import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Numerics

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

theorem model_scale (rest : Algebra Carrier) :
    Generic.scale (model rest) (dotOracle rest) (dot_support rest)=value32 scaleWord :=
  VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.scale_exact rest

theorem model_cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (d : FloatDType) (x : Carrier) :
    (model rest).cast p d d x=x := by cases d <;> rfl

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
theorem mul_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .mul (value32 a) (value32 b)=value32 (FP.mul .ieeeValue a b) := rfl
theorem sub_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .sub (value32 a) (value32 b)=value32 (FP.sub .ieeeValue a b) := rfl
theorem div_real (rest : Algebra Carrier) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model rest).binary p .real .div (value32 a) (value32 b)=value32 (FP.div .ieeeValue a b) := rfl
theorem neg_inf_model (rest : Algebra Carrier) :
    (model rest).negInf=value32 inf32 := rfl
theorem literal_zero_model (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0.0=value32 zero32 := by
  rw [show (0.0:ℝ)=0 by norm_num]
  exact literal_zero rest p

theorem scale_query_word (rest : Algebra Carrier) (col : Nat) :
    (model rest).cast none .bf16 .bf16 ((model rest).binary (some .fp32) .bf16 .mul
      (value16 (inputQ Bool.false col)) ((model rest).cast (some .fp32) .real .bf16 (value32 scaleWord))) =
      value16 (inputQ Bool.true col) := by
  rw [narrow_real,mul_bf,model_cast_same]
  by_cases h : col=0
  · simp only [inputQ,if_pos h,rawQ,Bool.false_eq_true,if_false,if_true]
    rfl
  · simp only [inputQ,if_neg h]
    exact congrArg value16 (by decide +kernel :
      FP.mul .ieeeValue zero16 (FP.cast .bf16 .ieeeValue scaleWord)=zero16)

theorem model_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).literal p .real 0=value32 zero32 := literal_zero rest p

def scaledDot (candidate : Bool) (w : FP.Value .fp32) : FP.Value .fp32 :=
  let rounded := FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue w)
  if candidate then rounded else FP.mul .ieeeValue rounded scaleWord

/-- The two score expressions differ only in when q is scaled. The source
precision annotations on the earlier dot cast are kept in each branch. -/
def applyScore (M : Algebra Carrier) (candidate : Bool) (blocked : Prop) [Decidable blocked]
    (dot scale : Carrier) : Carrier :=
  let rounded := M.cast (some .fp32) .bf16 .real (M.cast none .fp32 .bf16 dot)
  let scaled := if candidate then rounded else M.binary (some .fp32) .real .mul rounded scale
  let zero := if candidate then M.literal (some .fp32) .real 0.0 else M.literal (some .fp32) .real 0
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .add scaled
    (if blocked then M.negInf else zero))

def scoreScalar (rest : Algebra Carrier) (candidate : Bool) (col : Nat) :=
  applyScore (model rest) candidate (1<col) (value32 (rawDot candidate col)) (value32 scaleWord)

theorem score_scalar (rest : Algebra Carrier) (candidate : Bool) (col : Nat) :
    scoreScalar rest candidate col=value32 (scoreWord candidate col) := by
  have formula : scoreScalar rest candidate col =
      value32 (FP.add .ieeeValue (scaledDot candidate (rawDot candidate col))
        (if 1<col then inf32 else zero32)) := by
    cases candidate <;> by_cases h : 1<col <;>
      simp only [scoreScalar,applyScore,scaledDot,narrow_dot,widen_bf,mul_real,add_real,model_cast_same,neg_inf_model,
        literal_zero_model,model_zero,h,if_true,if_false,Bool.false_eq_true]
  rw [formula]
  by_cases z : col=0
  · subst col
    cases candidate <;> decide +kernel
  · by_cases o : col=1
    · subst col
      cases candidate <;> decide +kernel
    · have large : 1<col := by omega
      simp only [scoreWord,firstSecond,rawDot,if_neg z,if_neg o,if_pos large]
      cases candidate <;> decide +kernel

theorem exp_scalar (rest : Algebra Carrier) (candidate : Bool) (col : Nat) :
    (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (scoreWord candidate col)) (value32 zero32)) =
      value32 (expWord candidate col) := by
  have low : FP.sub .ieeeValue (lowScore candidate) zero32=lowScore candidate := by cases candidate <;> decide +kernel
  by_cases z : col=0
  · simpa only [scoreWord,expWord,firstSecond,if_pos z,sub_real,low] using exp_low rest candidate
  · by_cases o : col=1
    · simpa only [scoreWord,expWord,firstSecond,if_neg z,if_pos o,sub_real,zero_sub_zero] using exp_zero_model rest
    · simpa only [scoreWord,expWord,firstSecond,if_neg z,if_neg o,sub_real,inf_sub_zero] using exp_inf_model rest

#axiomsClean model_scale
#axiomsClean scale_query_word
#axiomsClean score_scalar
#axiomsClean exp_scalar
end
end VeriTile.Triton.FP.ScaleInGemm
