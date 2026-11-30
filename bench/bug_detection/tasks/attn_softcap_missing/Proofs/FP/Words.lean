import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.Model
namespace VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

def qWord (k : Fin 128) : FP.Value .bf16 := if k.val=0 then big16 else zero16
def kWord (key : Fin 64) (k : Fin 128) : FP.Value .bf16 := if key.val=0 then qWord k else zero16
def vWord (key : Fin 64) : FP.Value .bf16 := if key.val=0 then one16 else zero16

def dotWord (key : Fin 64) : FP.Value .fp32 := if key.val=0 then plusInf32 else zero32
def scoreWord (candidate : Bool) (key : Fin 64) : FP.Value .fp32 :=
  if key.val=0 then (if candidate then plusInf32 else capWord) else inf32

def maximumWord (candidate : Bool) : FP.Value .fp32 :=
  if candidate then plusInf32 else capWord

def eWord (candidate : Bool) (key : Fin 64) : FP.Value .fp32 :=
  if key.val=0 then (if candidate then FP.Value.qNaN .fp32 else one32) else zero32

def totalWord (candidate : Bool) : FP.Value .fp32 :=
  if candidate then FP.Value.qNaN .fp32 else one32

def pWord (candidate : Bool) (key : Fin 64) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (eWord candidate key) (totalWord candidate))

def resultWord16 (candidate : Bool) : FP.Value .bf16 :=
  if candidate then FP.Value.qNaN .bf16 else one16

def resultWord32 (candidate : Bool) : FP.Value .fp32 :=
  if candidate then FP.Value.qNaN .fp32 else one32

theorem qk_words (j : Fin 64) : wordDot 128 qWord (kWord j) = dotWord j := by
  by_cases first : j.val=0
  · have key : kWord j = qWord := by funext k; simp [kWord, first]
    rw [key]
    simp only [dotWord, first, ↓reduceIte]
    exact (by decide +kernel : wordDot 128 qWord qWord = plusInf32)
  · have key : kWord j = (fun _ => zero16) := by funext k; simp [kWord, first]
    rw [key]
    simp only [dotWord, first, ↓reduceIte]
    exact (by decide +kernel : wordDot 128 qWord (fun _ => zero16) = zero32)

theorem scores_max (candidate : Bool) :
    (List.finRange 64).foldl (fun acc j=>FP.MaximumExact.maximumValue acc (scoreWord candidate j))
       inf32 = maximumWord candidate := by
  cases candidate <;> decide +kernel

theorem exp_input (candidate : Bool) (j : Fin 64) :
    FP.sub .ieeeValue (scoreWord candidate j) (maximumWord candidate) =
      if j.val=0 then (if candidate then FP.Value.qNaN .fp32 else zero32) else inf32 := by
  cases candidate <;> by_cases first : j.val=0
  all_goals simp only [scoreWord, maximumWord, first, Bool.false_eq_true, ↓reduceIte]
  all_goals decide +kernel

theorem exponent_at (rest : Algebra Carrier) (candidate : Bool) (j : Fin 64) :
    FP.ExponentialExact.tlExp (expResidual rest) (FP.sub .ieeeValue (scoreWord candidate j) (maximumWord candidate)) =
      eWord candidate j := by
  rw [exp_input]
  cases candidate <;> by_cases first : j.val=0
  all_goals simp only [eWord, first, Bool.false_eq_true, ↓reduceIte, exp_inf, exp_zero, exp_nan]

theorem exponent_sum (candidate : Bool) :
    (List.finRange 64).foldl (fun acc j=>FP.add .ieeeValue acc (eWord candidate j)) zero32 =
      totalWord candidate := by
  cases candidate <;> decide +kernel

theorem divide_at (candidate : Bool) (j : Fin 64) :
    FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (eWord candidate j) (totalWord candidate)) = pWord candidate j := rfl

theorem final_dot (candidate : Bool) : wordDot 64 (pWord candidate) vWord = resultWord32 candidate := by
  cases candidate <;> decide +kernel

theorem narrow_result (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (resultWord32 candidate) = resultWord16 candidate := by
  cases candidate <;> decide +kernel

#axiomsClean qk_words
#axiomsClean scores_max
#axiomsClean exp_input
#axiomsClean exponent_at
#axiomsClean exponent_sum
#axiomsClean divide_at
#axiomsClean final_dot
#axiomsClean narrow_result
end
end VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
