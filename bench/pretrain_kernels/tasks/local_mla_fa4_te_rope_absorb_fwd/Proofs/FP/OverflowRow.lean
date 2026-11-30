import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OverflowRow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA
  (positiveInfinity negativeInfinity nan32 maximum32 unnormalized foldl_fixed softmaxValue softmaxValue_eval)
open VeriTile.Triton.FP.MaximumExact.Generic (magnitude sign nan zero greater maximum maximumValue)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000

private theorem retain_infinity (x : FP.Value .fp32) : maximum32 positiveInfinity x = positiveInfinity := by
  have ordinary : nan positiveInfinity.bits = Bool.false := by decide +kernel
  have zeroInf : zero positiveInfinity.bits = Bool.false := by decide +kernel
  have signInf : sign positiveInfinity.bits = Bool.false := by decide +kernel
  have magnitudeInf : magnitude positiveInfinity.bits = 255 * 2 ^ (FP.Format.fp32.fractionBits) := by decide +kernel
  cases status : nan x.bits
  · have capped : magnitude x.bits ≤ 255 * 2 ^ (FP.Format.fp32.fractionBits) := by
      have beyond : ¬ (255 * 2 ^ (FP.Format.fp32.fractionBits) < magnitude x.bits) :=
        of_decide_eq_false status
      omega
    have alternative : greater positiveInfinity.bits x.bits = Bool.true ∨ x = positiveInfinity := by
      cases signed : sign x.bits
      · by_cases smaller : magnitude x.bits < magnitude positiveInfinity.bits
        · exact Or.inl (by simp [greater, status, ordinary, signInf, signed, zeroInf, smaller])
        · have signBound : x.bits.toNat < 2 ^ (FP.Format.fp32.fractionBits + 8) :=
            Nat.lt_of_not_ge (of_decide_eq_false signed)
          have ordinaryBits : magnitude x.bits = x.bits.toNat := Nat.mod_eq_of_lt signBound
          have exactMagnitude : magnitude x.bits = magnitude positiveInfinity.bits := by omega
          have infBits : magnitude positiveInfinity.bits = positiveInfinity.bits.toNat := by decide +kernel
          have raw : x.bits.toNat = positiveInfinity.bits.toNat := by omega
          exact Or.inr (congrArg FP.Value.mk (BitVec.eq_of_toNat_eq raw))
      · exact Or.inl (by simp [greater, status, ordinary, signInf, signed, zeroInf])
    rcases alternative with higher | rfl
    · simp [maximumValue, maximum, ordinary, status, higher]
    · decide +kernel
  · simp [maximumValue, maximum, ordinary, status]

private theorem add_right_nan (x : FP.Value .fp32) : FP.add .ieeeValue x nan32 = nan32 := by
  have unchanged : FP.prepare .ieeeValue x = x := rfl
  have qnan : (FP.prepare .ieeeValue nan32).decode = .nan Bool.false Bool.false 4194304 := by decide +kernel
  simp only [FP.add, unchanged, qnan]
  cases x.decode <;> rfl

theorem add_left_nan (x : FP.Value .fp32) : FP.add .ieeeValue nan32 x = nan32 := by
  have unchanged : FP.prepare .ieeeValue x = x := rfl
  have qnan : (FP.prepare .ieeeValue nan32).decode = .nan Bool.false Bool.false 4194304 := by decide +kernel
  simp only [FP.add, unchanged, qnan]
  cases x.decode <;> rfl

private theorem div_right_nan (x : FP.Value .fp32) : FP.div .ieeeValue x nan32 = nan32 := by
  have unchanged : FP.prepare .ieeeValue x = x := rfl
  have qnan : (FP.prepare .ieeeValue nan32).decode = .nan Bool.false Bool.false 4194304 := by decide +kernel
  simp only [FP.div, unchanged, qnan]
  cases x.decode <;> rfl

theorem peak (logit : Fin 128 → FP.Value .fp32) (overflow : logit 0 = positiveInfinity) :
    (List.finRange 128).foldl (fun acc j => maximum32 acc (logit j)) negativeInfinity = positiveInfinity := by
  rw [List.finRange_succ, List.foldl_cons, overflow]
  have first : maximum32 negativeInfinity positiveInfinity = positiveInfinity := by decide +kernel
  rw [first]
  exact foldl_fixed _ _ _ (fun j _ => retain_infinity (logit j))

theorem denominator (rest : Algebra Word) (p : Option ComputeDType)
    (logit : Fin 128 → FP.Value .fp32) (overflow : logit 0 = positiveInfinity) :
    (List.finRange 128).foldl (fun acc j => FP.add .ieeeValue acc
      (unnormalized (FP.NonAbsorbWideScore.elementary (FP.NonAbsorbWideScore.witnessRest rest))
        p (logit j) positiveInfinity).f32) zero32 = nan32 := by
  rw [List.finRange_succ, List.foldl_cons, overflow]
  have x : unnormalized (FP.NonAbsorbWideScore.elementary (FP.NonAbsorbWideScore.witnessRest rest))
      p positiveInfinity positiveInfinity = store32 nan32 := by
    change (FP.NonAbsorbWideScore.model (FP.NonAbsorbWideScore.witnessRest rest)).unary p .exp
      (store32 (FP.sub .ieeeValue positiveInfinity positiveInfinity)) = _
    rw [show FP.sub .ieeeValue positiveInfinity positiveInfinity = nan32 by decide +kernel]
    exact (FP.NonAbsorbWideScore.exact_exps rest p).2.2
  rw [x]
  change (List.finRange 127 |>.map Fin.succ).foldl _ (FP.add .ieeeValue zero32 nan32) = _
  rw [add_right_nan]
  exact foldl_fixed _ _ _ (fun j _ => add_left_nan _)

theorem softmax_row (rest : Algebra Word) {rows : Nat} (source : Values Word .real [rows,128])
    (row : Fin rows) (logit : Fin 128 → FP.Value .fp32) (lane : Fin 128)
    (loads : ∀ j : Fin 128, source (row,j,PUnit.unit) = store32 (logit j))
    (overflow : logit 0 = positiveInfinity) :
    softmaxValue (FP.NonAbsorbWideScore.elementary (FP.NonAbsorbWideScore.witnessRest rest))
      source row (store32 (logit lane)) = store32 nan32 := by
  rw [softmaxValue_eval _ source row logit lane loads positiveInfinity nan32
    (peak logit overflow) (denominator rest _ logit overflow), div_right_nan]

#axiomsClean peak
#axiomsClean denominator
#axiomsClean softmax_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.OverflowRow
