import bench.bug_detection.tasks.attn_no_max_sub_fp16.Proofs.FP.Model
namespace VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 8000000

def qWord (k : Fin 128) : FP.Value .bf16 := if k.val=0 then big16 else zero16
def kWord (key : Fin 64) (k : Fin 128) : FP.Value .bf16 := if key.val=0 then qWord k else zero16
def vWord (key : Fin 64) : FP.Value .bf16 := if key.val=0 then one16 else zero16

def dotWord (key : Fin 64) : FP.Value .fp32 := if key.val=0 then rawDot32 else zero32
def scoreWord (key : Fin 64) : FP.Value .fp32 := if key.val=0 then largeScore else inf32
def eWord (key : Fin 64) : FP.Value .fp32 := if key.val=0 then one32 else zero32
def eHalfWord (key : Fin 64) : FP.Value .fp32 := if key.val=0 then plusInf32 else zero32

def pWord (candidate : Bool) (key : Fin 64) : FP.Value .bf16 :=
  if candidate then
    FP.cast .bf16 .ieeeValue (asHalf (FP.div .ieeeValue (eHalfWord key) plusInf32))
  else FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (eWord key) one32)

def resultWord16 (candidate : Bool) : FP.Value .bf16 :=
  if candidate then FP.Value.qNaN .bf16 else one16

def resultWord32 (candidate : Bool) : FP.Value .fp32 :=
  if candidate then FP.Value.qNaN .fp32 else one32

theorem qk_words (j : Fin 64) : wordDot 128 qWord (kWord j) = dotWord j := by
  by_cases first : j.val=0
  · have key : kWord j = qWord := by funext k; simp [kWord, first]
    rw [key]
    simp only [dotWord, first, ↓reduceIte]
    exact (by decide +kernel : wordDot 128 qWord qWord = rawDot32)
  · have key : kWord j = (fun _ => zero16) := by funext k; simp [kWord, first]
    rw [key]
    simp only [dotWord, first, ↓reduceIte]
    exact (by decide +kernel : wordDot 128 qWord (fun _ => zero16) = zero32)

theorem scores_max :
    (List.finRange 64).foldl (fun acc j => FP.MaximumExact.maximumValue acc (scoreWord j)) inf32 =
      largeScore := by decide +kernel

theorem score_sub_zero : FP.sub .ieeeValue largeScore largeScore = zero32 := by decide +kernel
theorem score_sub_inf : FP.sub .ieeeValue inf32 largeScore = inf32 := by decide +kernel

theorem exponent_at (rest : Algebra Carrier) (j : Fin 64) :
    FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue (scoreWord j) largeScore) = eWord j := by
  by_cases first : j.val=0 <;> simp only [scoreWord, eWord, first, ↓reduceIte,
    score_sub_zero, score_sub_inf, exp_zero, exp_inf]

theorem half_exp_at (rest : Algebra Carrier) (j : Fin 64) :
    asHalf (FP.ExponentialExact.tlExp (expResidual rest) (asHalf (scoreWord j))) = eHalfWord j := by
  by_cases first : j.val=0
  · simp only [scoreWord, eHalfWord, first, ↓reduceIte, score_overflows_half]
    have value : FP.ExponentialExact.tlExp (expResidual rest) plusInf32 = plusInf32 := by
      have product : FP.mul .ieeeValue plusInf32 FP.ExponentialExact.log2e = plusInf32 := by decide +kernel
      simpa only [FP.ExponentialExact.tlExp, product, FP.ExponentialExact.ex2Approx] using
        FP.ExponentialExact.special_pos_inf (expResidual rest)
    rw [value, half_positive_inf]
  · simp only [scoreWord, eHalfWord, first, ↓reduceIte, half_negative_inf, exp_inf, half_zero]

theorem exponent_sum :
    (List.finRange 64).foldl (fun acc j => FP.add .ieeeValue acc (eWord j)) zero32 = one32 := by
  decide +kernel

theorem exponent_half_sum :
    (List.finRange 64).foldl (fun acc j => addHalf acc (eHalfWord j)) zero32 = plusInf32 := by
  decide +kernel

theorem final_dot (candidate : Bool) : wordDot 64 (pWord candidate) vWord = resultWord32 candidate := by
  cases candidate <;> decide +kernel

theorem narrow_result (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (resultWord32 candidate) = resultWord16 candidate := by
  cases candidate <;> decide +kernel

#axiomsClean qk_words
#axiomsClean scores_max
#axiomsClean score_sub_zero
#axiomsClean score_sub_inf
#axiomsClean exponent_at
#axiomsClean half_exp_at
#axiomsClean exponent_sum
#axiomsClean exponent_half_sum
#axiomsClean final_dot
#axiomsClean narrow_result
end
end VeriTile.Bench.BugDetection.attn_no_max_sub_fp16.SourceGraph
