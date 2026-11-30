import bench.bug_detection.tasks.ben_ce_vocab_parallel.Proofs.FP.Certificates
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Model

namespace VeriTile.Triton.FP.VocabParallel
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def high16 := FP.Value.ofBits .bf16 0x4b00
def low16 := FP.Value.ofBits .bf16 0x4a80
def high32 := FP.Value.ofBits .fp32 0x4b000000
def low32 := FP.Value.ofBits .fp32 0x4a800000
def shifted32 := FP.Value.ofBits .fp32 0xca800000
def twice := FP.Value.ofBits .fp32 0x40000000
def four := FP.Value.ofBits .fp32 0x40800000
def originalLSE := FP.Value.ofBits .fp32 0x4b000001
def candidateLSE := FP.Value.ofBits .fp32 0x4b000002

def input16 (column : Nat) := if column%512<2 then high16 else low16
def input32 (column : Nat) := if column%512<2 then high32 else low32
def expWord (column : Nat) := if column%512<2 then one32 else zero32

/-- The finite negative argument is below half the least FP32 subnormal.
The only two logs reached in these executions are log 2 and log 4. -/
def model (rest : Algebra Carrier) : Algebra Carrier :=
  let base := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest
  {base with unary := fun p op a => match op with
    | .exp => if a.2=shifted32 then value32 zero32 else base.unary p op a
    | .log => if a.2=twice then value32 logWord2 else if a.2=four then value32 logWord4 else base.unary p op a
    | _ => base.unary p op a }

theorem decode_shift : shifted32.toRat? = some (-4194304) := by decide +kernel
theorem widen_word (col : Nat) : FP.cast .fp32 .ieeeValue (input16 col) = input32 col := by
  unfold input16 input32
  split <;> decide +kernel

theorem zero_exp (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 zero32) = value32 one32 := by
  change (if zero32=shifted32 then value32 zero32 else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) zero32)) = _
  rw [if_neg (by decide +kernel : zero32≠shifted32),exp_zero]

theorem low_exp (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .exp (value32 shifted32) = value32 zero32 := by
  change (if shifted32=shifted32 then value32 zero32 else
    value32 (FP.ExponentialExact.tlExp (expResidual rest) shifted32)) = _
  rw [if_pos rfl]

theorem exp_lane (rest : Algebra Carrier) (col : Nat) :
    (model rest).unary (some .fp32) .exp
      ((model rest).binary (some .fp32) .real .sub (value32 (input32 col)) (value32 high32)) =
      value32 (expWord col) := by
  by_cases h : col%512<2
  · simp only [input32,expWord,if_pos h]
    have sub : (model rest).binary (some .fp32) .real .sub (value32 high32) (value32 high32) =
        value32 zero32 := congrArg value32 (by decide +kernel : FP.sub .ieeeValue high32 high32=zero32)
    rw [sub]
    exact zero_exp rest
  · simp only [input32,expWord,if_neg h]
    have sub : (model rest).binary (some .fp32) .real .sub (value32 low32) (value32 high32) =
        value32 shifted32 := congrArg value32 (by decide +kernel : FP.sub .ieeeValue low32 high32=shifted32)
    rw [sub]
    exact low_exp rest

theorem stays_max (col : Nat) : FP.MaximumExact.maximumValue high32 (input32 col)=high32 := by
  unfold input32
  split <;> decide +kernel

theorem column_max (start n : Nat) (aligned : start%512=0) :
    (List.finRange (n+1)).foldl
      (fun acc j => FP.MaximumExact.maximumValue acc (input32 (start+j.val))) inf32=high32 := by
  rw [List.finRange_succ,List.foldl_cons]
  have first : FP.MaximumExact.maximumValue inf32 (input32 (start+(0:Nat)))=high32 := by
    simp only [Nat.add_zero,input32,aligned,show (0:Nat)<2 by decide, if_true]
    decide +kernel
  change ((List.finRange n).map Fin.succ).foldl _ (FP.MaximumExact.maximumValue inf32 (input32 start))=_
  rw [show FP.MaximumExact.maximumValue inf32 (input32 start)=high32 by simpa only [Nat.add_zero] using first]
  apply fold_fixed
  intro j _
  exact stays_max (start+j.val)

def sumWord (acc : FP.Value .fp32) (col : Nat) := FP.add .ieeeValue acc (expWord col)

theorem half_range (start : Nat) (aligned : start%512=0) (seed after : FP.Value .fp32)
    (leading : FP.add .ieeeValue (FP.add .ieeeValue seed one32) one32=after)
    (stable : FP.add .ieeeValue after zero32=after) :
    (List.range' start 512).foldl sumWord seed=after := by
  rw [show (512:Nat)=2+510 by decide,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append]
  have next1 : (start+1)%512=1 := by omega
  have first : (List.range' start 2).foldl sumWord seed=after := by
    change sumWord (sumWord seed start) (start+1)=after
    simpa only [sumWord,expWord,aligned,next1,show (0:Nat)<2 by decide,show (1:Nat)<2 by decide,if_true] using leading
  rw [first]
  apply fold_fixed
  intro col member
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp member
  have modcol : col%512=j+2 := by omega
  have nonzero : ¬ col%512<2 := by omega
  simpa only [sumWord,expWord,if_neg nonzero] using stable

theorem half_sum (start : Nat) (aligned : start%512=0) :
    (List.finRange 512).foldl (fun acc j => sumWord acc (start+j.val)) zero32=twice := by
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val 512 (fun acc j => sumWord acc (start+j)) zero32]
  have map : (List.range' 0 512).map (start+·) = List.range' start 512 := by
    apply List.ext_getElem
    · simp
    · intro i h _ 
      simpa [List.getElem_range'] using (rfl : start+i=start+i)
  rw [←List.foldl_map,map]
  exact half_range start aligned _ _ (by decide +kernel) (by decide +kernel)

theorem whole_sum :
    (List.finRange 1024).foldl (fun acc j => sumWord acc j.val) zero32=four := by
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_finRange_val 1024 sumWord zero32]
  change (List.range' 0 (512+512)).foldl sumWord zero32=_
  rw [VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.foldl_interval_append,half_range 0 (by decide) zero32 twice (by decide +kernel) (by decide +kernel)]
  exact half_range 512 (by decide) _ _ (by decide +kernel) (by decide +kernel)

theorem log2_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .log (value32 twice)=value32 logWord2 := by
  change (if twice=twice then value32 logWord2 else if twice=four then value32 logWord4
    else (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).unary (some .fp32) .log (value32 twice)) = _
  rw [if_pos rfl]

theorem log4_model (rest : Algebra Carrier) :
    (model rest).unary (some .fp32) .log (value32 four)=value32 logWord4 := by
  change (if four=twice then value32 logWord2 else if four=four then value32 logWord4
    else (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model rest).unary (some .fp32) .log (value32 four)) = _
  rw [if_neg (by decide +kernel : four≠twice),if_pos rfl]

theorem add_log2 : FP.add .ieeeValue high32 logWord2=originalLSE := by decide +kernel
theorem add_log4 : FP.add .ieeeValue high32 logWord4=originalLSE := by decide +kernel
theorem add_rounded_merge : FP.add .ieeeValue originalLSE logWord2=candidateLSE := by decide +kernel

theorem model_word_max (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .max (value32 a) (value32 b) =
      value32 (FP.MaximumExact.maximumValue a b) := rfl

theorem model_word_sub (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .sub (value32 a) (value32 b) =
      value32 (FP.sub .ieeeValue a b) := rfl

theorem model_word_add (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (model rest).binary (some .fp32) .real .add (value32 a) (value32 b) =
      value32 (FP.add .ieeeValue a b) := rfl

theorem model_word_cast (rest : Algebra Carrier) (a : FP.Value .fp32) :
    (model rest).cast none .real .bf16 (value32 a) = value16 (FP.cast .bf16 .ieeeValue a) := rfl

theorem merge_max : FP.MaximumExact.maximumValue originalLSE originalLSE=originalLSE := by decide +kernel
theorem subtract_equal : FP.sub .ieeeValue originalLSE originalLSE=zero32 := by decide +kernel
theorem add_units : FP.add .ieeeValue one32 one32=twice := by decide +kernel

def outputWord (candidate : Bool) :=
  if candidate then FP.Value.ofBits .bf16 0x4000 else FP.Value.ofBits .bf16 0x3f80

theorem original_word :
    FP.cast .bf16 .ieeeValue (FP.sub .ieeeValue originalLSE high32)=outputWord Bool.false := by decide +kernel

theorem candidate_word :
    FP.cast .bf16 .ieeeValue (FP.sub .ieeeValue candidateLSE high32)=outputWord Bool.true := by decide +kernel

#axiomsClean underflow_threshold
#axiomsClean exp_lane
#axiomsClean column_max
#axiomsClean half_range
#axiomsClean half_sum
#axiomsClean whole_sum
#axiomsClean add_rounded_merge
end
end VeriTile.Triton.FP.VocabParallel
