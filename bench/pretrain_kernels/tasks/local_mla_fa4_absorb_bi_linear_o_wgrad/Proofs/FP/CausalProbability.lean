import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized softmaxValue softmaxValue_eval foldl_fixed)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (elementary model witnessRest attention_scores exact_exps newCausalWord causalOff)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private abbrev scaledScore := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore

def score (row lane : Fin 128) : FP.Value .fp32 :=
  if lane.val ≤ row.val then scaledScore else negativeInfinity

def weight (row lane : Fin 128) : FP.Value .fp32 :=
  if lane.val ≤ row.val then one32 else zero32

theorem score_at (group : Fin 8) (row lane : Fin 128) :
    newCausalWord (group.val * 16384 + row.val * 128 + lane.val) = score row lane := by
  have rowLt := row.isLt
  have laneLt := lane.isLt
  have rowIndex : (group.val * 16384 + row.val * 128 + lane.val) / 128 % 128 = row.val := by omega
  have laneIndex : (group.val * 16384 + row.val * 128 + lane.val) % 128 = lane.val := by omega
  unfold newCausalWord causalOff score
  rw [rowIndex,laneIndex]
  by_cases onSide : lane.val ≤ row.val
  · have noMask : ¬ (row.val : Int) < (lane.val : Int) := by omega
    rw [decide_eq_false noMask, if_pos onSide]
    rfl
  · have mask : (row.val : Int) < (lane.val : Int) := by omega
    rw [decide_eq_true mask, if_neg onSide]
    rfl

private theorem peak_after_first (row target : Fin 128) :
    maximum32 scaledScore (score row target) = scaledScore := by
  unfold score
  split <;> decide +kernel

theorem peak (row : Fin 128) :
    (List.finRange 128).foldl (fun a lane => maximum32 a (score row lane)) negativeInfinity =
      scaledScore := by
  have first : maximum32 negativeInfinity (score row 0) = scaledScore := by
    change maximum32 negativeInfinity
      (if (0 : Nat) ≤ row.val then scaledScore else negativeInfinity) = scaledScore
    rw [if_pos (Nat.zero_le _)]
    decide +kernel
  rw [List.finRange_succ,List.foldl_cons,first]
  exact foldl_fixed _ _ _ (fun lane _ => peak_after_first row lane)

theorem numerator (rest : Algebra Word) (p : Option ComputeDType) (row lane : Fin 128) :
    unnormalized (elementary (witnessRest rest)) p (score row lane) scaledScore =
      store32 (weight row lane) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (score row lane) scaledScore)) = _
  unfold score weight
  by_cases onSide : lane.val ≤ row.val
  · rw [if_pos onSide, if_pos onSide, attention_scores.2.2.2.2.2.2.1]
    exact (exact_exps rest p).1
  · rw [if_neg onSide, if_neg onSide, attention_scores.2.2.2.2.2.2.2.1]
    exact (exact_exps rest p).2.1

def countWord (n : Nat) : FP.Value .fp32 :=
  FP.round .fp32 .ieeeValue (n : Rat)

private theorem count_add_zero (n : Fin 129) :
    FP.add .ieeeValue (countWord n.val) zero32 = countWord n.val := by
  have checked : ∀ k : Fin 129, FP.add .ieeeValue (countWord k.val) zero32 = countWord k.val := by
    decide +kernel
  exact checked n

private theorem count_add_one (n : Fin 128) :
    FP.add .ieeeValue (countWord n.val) one32 = countWord (n.val + 1) := by
  have checked : ∀ k : Fin 128, FP.add .ieeeValue (countWord k.val) one32 = countWord (k.val + 1) := by
    decide +kernel
  exact checked n

private theorem fold_count (row : Fin 128) (lanes : List (Fin 128)) (start : Nat)
    (fits : start + lanes.length ≤ 128) :
    lanes.foldl (fun a lane => FP.add .ieeeValue a (weight row lane)) (countWord start) =
      countWord (start + lanes.countP (fun lane => decide (lane.val ≤ row.val))) := by
  induction lanes generalizing start with
  | nil => simp
  | cons lane tail ih =>
    simp only [List.length_cons] at fits
    rw [List.foldl_cons,weight]
    by_cases active : lane.val ≤ row.val
    · rw [if_pos active, show FP.add .ieeeValue (countWord start) one32 = countWord (start+1) from
        count_add_one ⟨start,by omega⟩, ih (start+1) (by omega)]
      have activeFin : lane ≤ row := active
      simp [List.countP_cons, activeFin, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm]
    · rw [if_neg active, show FP.add .ieeeValue (countWord start) zero32 = countWord start from
        count_add_zero ⟨start,by omega⟩, ih start (by omega)]
      have inactiveFin : ¬ lane ≤ row := active
      simp [List.countP_cons, inactiveFin]

def activeCount (row : Fin 128) : Nat :=
  (List.finRange 128).countP (fun lane => decide (lane.val ≤ row.val))

theorem active_count_pos (row : Fin 128) : 0 < activeCount row := by
  apply List.countP_pos_iff.mpr
  exact ⟨0, by simp, decide_eq_true (Nat.zero_le _)⟩

theorem active_count_le (row : Fin 128) : activeCount row ≤ 128 := by
  unfold activeCount
  simpa only [List.length_finRange] using
    (List.countP_le_length (p := fun lane : Fin 128 => decide (lane.val ≤ row.val)) (l := List.finRange 128))

theorem denominator (rest : Algebra Word) (p : Option ComputeDType) (row : Fin 128) :
    (List.finRange 128).foldl (fun a lane => FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (score row lane) scaledScore).f32) zero32 =
      countWord (activeCount row) := by
  simp only [numerator,store32]
  have zeroWord : countWord 0 = zero32 := by decide +kernel
  rw [← zeroWord]
  simpa only [Nat.zero_add, activeCount] using fold_count row (List.finRange 128) 0 (by simp)

def probability (row lane : Fin 128) : FP.Value .fp32 :=
  FP.div .ieeeValue (weight row lane) (countWord (activeCount row))

theorem program_probability {rows : Nat} (rest : Algebra Word) (source : Values Word .real [rows,128])
    (row : Fin rows) (causalRow lane : Fin 128)
    (loads : ∀ l : Fin 128, source (row,l,PUnit.unit) = store32 (score causalRow l)) :
    softmaxValue (elementary (witnessRest rest)) source row (store32 (score causalRow lane)) =
      store32 (probability causalRow lane) := by
  rw [softmaxValue_eval (elementary (witnessRest rest)) source row (score causalRow) lane loads
    scaledScore (countWord (activeCount causalRow)) (peak causalRow) (denominator rest _ causalRow),
    numerator]
  rfl

#axiomsClean score_at
#axiomsClean peak
#axiomsClean numerator
#axiomsClean active_count_pos
#axiomsClean active_count_le
#axiomsClean denominator
#axiomsClean program_probability

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability
