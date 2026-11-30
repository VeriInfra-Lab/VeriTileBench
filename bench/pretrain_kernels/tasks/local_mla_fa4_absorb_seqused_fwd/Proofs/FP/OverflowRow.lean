import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.OverflowRow

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA
  (positiveInfinity negativeInfinity nan32 maximum32 unnormalized foldl_fixed)
open VeriTile.Triton.FP.MaximumExact.Generic (magnitude sign nan zero greater maximum maximumValue)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 17000000

def softmaxValue {rows n : Nat} (rest : Algebra Word) (source : Values Word .real [rows,n])
    (row : Fin rows) (selected : Word) : Word :=
  let p := some ComputeDType.fp32
  let M := VeriTile.Triton.FP.FA4MLA.model rest
  M.cast p .real .real (M.binary p .real .div
    (M.unary p .exp (M.binary p .real .sub selected (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
    (M.reduceSum p 1 Bool.false
      (M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
        (M.reduceMax p 1 Bool.true source)) (row,PUnit.unit)))

private theorem softmaxValue_eval (rest : Algebra Word) {rows n : Nat} (source : Values Word .real [rows,n])
    (row : Fin rows) (logits : Fin n→FP.Value .fp32) (chosen : Fin n)
    (reads : ∀ j : Fin n, source (row,j,PUnit.unit)=store32 (logits j))
    (peak denominator : FP.Value .fp32)
    (maxima : (List.finRange n).foldl (fun acc j=>maximum32 acc (logits j)) negativeInfinity=peak)
    (sum : (List.finRange n).foldl (fun acc j=>FP.add .ieeeValue acc
      (unnormalized rest (some .fp32) (logits j) peak).f32) zero32=denominator) :
    softmaxValue rest source row (store32 (logits chosen)) =
      store32 (FP.div .ieeeValue (unnormalized rest (some .fp32) (logits chosen) peak).f32 denominator) := by
  let p := some ComputeDType.fp32
  let M := VeriTile.Triton.FP.FA4MLA.model rest
  have maximum_read :
      (List.finRange n).foldl (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32)
        negativeInfinity=peak := by
    simpa only [reads,store32] using maxima
  have flat : M.reduceMax p 1 Bool.false source (row,PUnit.unit)=store32 peak := by
    change store32 ((List.finRange n).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  have kept : M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)=store32 peak := by
    change store32 ((List.finRange n).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  let weights : Values Word .real [rows,n] :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
      (M.reduceMax p 1 Bool.true source)
  have weight (j : Fin n) : weights (row,j,PUnit.unit)=unnormalized rest p (logits j) peak := by
    change M.unary p .exp (M.binary p .real .sub (source (row,j,PUnit.unit))
      (M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)))=_
    rw [reads,kept]
    rfl
  have total : M.reduceSum p 1 Bool.false weights (row,PUnit.unit)=store32 denominator := by
    change store32 ((List.finRange n).foldl
      (fun acc j=>FP.add .ieeeValue acc (weights (row,j,PUnit.unit)).f32) zero32)=_
    simp only [weight]
    exact congrArg store32 sum
  unfold softmaxValue
  change M.cast p .real .real
    (M.binary p .real .div (M.unary p .exp (M.binary p .real .sub
      (store32 (logits chosen)) (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
      (M.reduceSum p 1 Bool.false weights (row,PUnit.unit))) = _
  rw [flat,total]
  rfl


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

theorem peak (logit : Fin 288 → FP.Value .fp32) (overflow : logit 0 = positiveInfinity) :
    (List.finRange 288).foldl (fun acc j => maximum32 acc (logit j)) negativeInfinity = positiveInfinity := by
  rw [List.finRange_succ, List.foldl_cons, overflow]
  have first : maximum32 negativeInfinity positiveInfinity = positiveInfinity := by decide +kernel
  rw [first]
  exact foldl_fixed _ _ _ (fun j _ => retain_infinity (logit j))

theorem denominator (rest : Algebra Word) (p : Option ComputeDType)
    (logit : Fin 288 → FP.Value .fp32) (overflow : logit 0 = positiveInfinity) :
    (List.finRange 288).foldl (fun acc j => FP.add .ieeeValue acc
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
  change (List.finRange 287 |>.map Fin.succ).foldl _ (FP.add .ieeeValue zero32 nan32) = _
  rw [add_right_nan]
  exact foldl_fixed _ _ _ (fun j _ => add_left_nan _)

theorem softmax_row (rest : Algebra Word) {rows : Nat} (source : Values Word .real [rows,288])
    (row : Fin rows) (logit : Fin 288 → FP.Value .fp32) (lane : Fin 288)
    (loads : ∀ j : Fin 288, source (row,j,PUnit.unit) = store32 (logit j))
    (overflow : logit 0 = positiveInfinity) :
    softmaxValue (FP.NonAbsorbWideScore.elementary (FP.NonAbsorbWideScore.witnessRest rest))
      source row (store32 (logit lane)) = store32 nan32 := by
  rw [softmaxValue_eval _ source row logit lane loads positiveInfinity nan32
    (peak logit overflow) (denominator rest _ logit overflow), div_right_nan]

#axiomsClean peak
#axiomsClean denominator
#axiomsClean softmax_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.OverflowRow
