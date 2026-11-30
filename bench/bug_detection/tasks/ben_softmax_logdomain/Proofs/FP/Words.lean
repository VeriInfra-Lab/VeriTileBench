import bench.bug_detection.tasks.ben_softmax_logdomain.Proofs.FP.Certificates
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.LogSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

def sample (col : Nat) : FP.Value .bf16 :=
  if col < 128 then lowWord else zero16

def input32 (col : Nat) : FP.Value .fp32 :=
  if col < 128 then lowFP32 else zero32

def exp32 (col : Nat) : FP.Value .fp32 :=
  if col < 128 then lowExp else one32

/-- In the selected software profile, all encountered nonzero arguments to
exp and log have strict rational nearest-rounding certificates. -/
def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with unary := fun p op a =>
    match op with
    | .exp =>
      if a.2 = lowFP32 then value32 lowExp
      else if a.2 = restoredArg then value32 restoredExp
      else if a.2 = zeroRestoredArg then value32 zeroRestoredExp
      else base.unary p op a
    | .log => if a.2 = sumWord then value32 logWord else base.unary p op a
    | _ => base.unary p op a }

theorem widen_word (col : Nat) :
    FP.cast .fp32 .ieeeValue (sample col) = input32 col := by
  by_cases h : col<128
  · simp only [sample,input32,h,if_true]
    decide +kernel
  · simp only [sample,input32,h,if_false]
    exact widen_zero

theorem center_word (col : Nat) :
    FP.sub .ieeeValue (input32 col) zero32 = input32 col := by
  unfold input32
  split <;> decide +kernel

theorem exp_lane (rest : Algebra Carrier) (col : Nat) :
    (model rest).unary (some .fp32) .exp (value32 (input32 col)) = value32 (exp32 col) := by
  have first : zero32 ≠ lowFP32 := by decide +kernel
  have second : zero32 ≠ restoredArg := by decide +kernel
  have third : zero32 ≠ zeroRestoredArg := by decide +kernel
  by_cases h : col<128
  · simp only [input32,exp32,h,if_true,model,value32]
    rfl
  · simp only [input32,exp32,h,if_false]
    change (if zero32 = lowFP32 then value32 lowExp
      else if zero32 = restoredArg then value32 restoredExp
      else if zero32 = zeroRestoredArg then value32 zeroRestoredExp
      else value32 (FP.ExponentialExact.tlExp (expResidual rest) zero32)) = value32 one32
    rw [if_neg first,if_neg second,if_neg third,exp_zero]

theorem max_words :
    (List.finRange 256).foldl (fun acc k => FP.MaximumExact.maximumValue acc (input32 k.val)) inf32 = zero32 := by
  decide +kernel

theorem sum_words :
    (List.finRange 256).foldl (fun acc k => FP.add .ieeeValue acc (exp32 k.val)) zero32 = sumWord := by
  decide +kernel

def outputWord (candidate : Bool) : FP.Value .bf16 :=
  if candidate then FP.Value.ofBits .bf16 0x3b7f else FP.Value.ofBits .bf16 0x3b7e

theorem log_total (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .log (value32 sumWord) = value32 logWord := by
  change (if sumWord=sumWord then value32 logWord
    else (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).unary (some .fp32) .log (value32 sumWord)) = _
  rw [if_pos rfl]

theorem restored_arg : FP.sub .ieeeValue lowFP32 logWord = restoredArg := by decide +kernel

theorem exp_restored (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 restoredArg) = value32 restoredExp := by
  have h : restoredArg ≠ lowFP32 := by decide +kernel
  change (if restoredArg=lowFP32 then value32 lowExp else if restoredArg=restoredArg then
    value32 restoredExp else if restoredArg=zeroRestoredArg then value32 zeroRestoredExp else
    (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).unary (some .fp32) .exp (value32 restoredArg)) = _
  rw [if_neg h,if_pos rfl]

theorem original_output_word :
    FP.cast .bf16 .ieeeValue (FP.div .ieeeValue lowExp sumWord) = outputWord Bool.false := by decide +kernel

theorem candidate_output_word :
    FP.cast .bf16 .ieeeValue restoredExp = outputWord Bool.true := by decide +kernel

theorem output_distinct : Cell.mk .bf16 (value16 (outputWord Bool.false)) ≠
    Cell.mk .bf16 (value16 (outputWord Bool.true)) := by
  intro equal
  have words := congrArg (fun c : Cell Carrier => (Cell.read .bf16 c).1.bits.toNat) equal
  change 0x3b7e=0x3b7f at words
  omega

#axiomsClean widen_word
#axiomsClean center_word
#axiomsClean exp_lane
#axiomsClean max_words
#axiomsClean sum_words
#axiomsClean log_total
#axiomsClean restored_arg
#axiomsClean exp_restored
#axiomsClean original_output_word
#axiomsClean candidate_output_word
#axiomsClean output_distinct
end
end VeriTile.Triton.FP.LogSoftmax
