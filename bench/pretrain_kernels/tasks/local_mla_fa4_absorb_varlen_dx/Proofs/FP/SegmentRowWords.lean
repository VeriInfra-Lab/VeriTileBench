import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateLogNormalizerWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.SegmentRowWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized foldl_fixed)
open VeriTile.Triton.FP.NonAbsorbWideScore (elementary witnessRest exact_exps)
open local_mla_fa4_absorb_bi_linear_o_wgrad.CausalProbability (countWord)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog log_count encode)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)
open local_mla_fa4_absorb_dx.CandidateLogNormalizerWords (added_log)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev finiteScore := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore

def logit (row lane : Nat) : FP.Value .fp32 :=
  if lane ≤ row then finiteScore else negativeInfinity

def weight (row lane : Nat) : FP.Value .fp32 :=
  if lane ≤ row then one32 else zero32

def activeCount {n : Nat} (row : Fin n) : Nat :=
  (List.finRange n).countP (fun lane => decide (lane.val ≤ row.val))

theorem active_pos {n : Nat} (row : Fin n) : 0 < activeCount row := by
  apply List.countP_pos_iff.mpr
  exact ⟨⟨0, Nat.zero_lt_of_lt row.isLt⟩, by simp, decide_eq_true (Nat.zero_le _)⟩

theorem active_bound {n : Nat} (row : Fin n) : activeCount row ≤ n := by
  unfold activeCount
  simpa only [List.length_finRange] using
    (List.countP_le_length (p := fun lane : Fin n => decide (lane.val ≤ row.val)) (l := List.finRange n))

theorem peak {n : Nat} (row : Fin n) :
    (List.finRange n).foldl (fun a (j : Fin n) => maximum32 a (logit row.val j.val))
      negativeInfinity = finiteScore := by
  cases n with
  | zero => exact Fin.elim0 row
  | succ n =>
    have first : maximum32 negativeInfinity (logit row.val (0 : Fin (n + 1)).val) = finiteScore := by
      change maximum32 negativeInfinity (logit row.val 0) = finiteScore
      simp only [logit, if_pos (Nat.zero_le _)]
      decide +kernel
    rw [List.finRange_succ, List.foldl_cons, first]
    exact foldl_fixed _ _ _ (fun _ _ => by unfold logit; split <;> decide +kernel)

theorem numerator (rest : Algebra Word) (p : Option ComputeDType) (row lane : Nat) :
    unnormalized (elementary (witnessRest rest)) p (logit row lane) finiteScore =
      store32 (weight row lane) := by
  unfold logit weight
  by_cases active : lane ≤ row
  · rw [if_pos active, if_pos active]
    change (VeriTile.Triton.FP.NonAbsorbWideScore.model (witnessRest rest)).unary p .exp
      (store32 (FP.sub .ieeeValue finiteScore finiteScore)) = _
    rw [show FP.sub .ieeeValue finiteScore finiteScore = zero32 by decide +kernel]
    exact (exact_exps rest p).1
  · rw [if_neg active, if_neg active]
    change (VeriTile.Triton.FP.NonAbsorbWideScore.model (witnessRest rest)).unary p .exp
      (store32 (FP.sub .ieeeValue negativeInfinity finiteScore)) = _
    rw [show FP.sub .ieeeValue negativeInfinity finiteScore = negativeInfinity by decide +kernel]
    exact (exact_exps rest p).2.1

private theorem add_zero : ∀ n : Fin 129, FP.add .ieeeValue (countWord n.val) zero32 = countWord n.val := by
  decide +kernel

private theorem add_one : ∀ n : Fin 128, FP.add .ieeeValue (countWord n.val) one32 =
    countWord (n.val + 1) := by
  decide +kernel

private theorem fold_count {n : Nat} (row : Fin n) (lanes : List (Fin n)) (initial : Nat)
    (fits : initial + lanes.length ≤ 128) :
    lanes.foldl (fun sum lane => FP.add .ieeeValue sum (weight row.val lane.val)) (countWord initial) =
      countWord (initial + lanes.countP (fun lane => decide (lane.val ≤ row.val))) := by
  induction lanes generalizing initial with
  | nil => simp
  | cons lane tail ih =>
    simp only [List.length_cons] at fits
    rw [List.foldl_cons, weight]
    by_cases active : lane.val ≤ row.val
    · rw [if_pos active, add_one ⟨initial, by omega⟩, ih (initial + 1) (by omega)]
      have yes : lane ≤ row := active
      simp [yes, Nat.add_assoc, Nat.add_comm]
    · rw [if_neg active, add_zero ⟨initial, by omega⟩, ih initial (by omega)]
      have no : ¬ lane ≤ row := active
      simp [no]

theorem total (rest : Algebra Word) (p : Option ComputeDType) {n : Nat}
    (bound : n ≤ 128) (row : Fin n) :
    (List.finRange n).foldl (fun sum (j : Fin n) =>
      FP.add .ieeeValue sum (unnormalized (elementary (witnessRest rest)) p
        (logit row.val j.val) finiteScore).f32) zero32 = countWord (activeCount row) := by
  simp only [numerator, store32]
  have zeroWord : countWord 0 = zero32 := by decide +kernel
  rw [← zeroWord]
  simpa only [Nat.zero_add, activeCount] using
    fold_count row (List.finRange n) 0 (by simpa using bound)

def probability {n : Nat} (row lane : Fin n) : FP.Value .fp32 :=
  FP.div .ieeeValue (weight row.val lane.val) (countWord (activeCount row))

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


theorem normalized {rows n : Nat} (rest : Algebra Word) (fits : n ≤ 128)
    (source : Values Word .real [rows, n]) (i : Fin rows) (row lane : Fin n)
    (reads : ∀ j : Fin n, source (i, j, PUnit.unit) = store32 (logit row.val j.val)) :
    softmaxValue (elementary (witnessRest rest)) source i (store32 (logit row.val lane.val)) =
      store32 (probability row lane) := by
  rw [softmaxValue_eval (elementary (witnessRest rest)) source i (fun j => logit row.val j.val)
    lane reads finiteScore (countWord (activeCount row)) (peak row) (total rest _ fits row), numerator]
  rfl

def logRow {rows n : Nat} (rest : Algebra Word) (source : Values Word .real [rows, n])
    (i : Fin rows) : Word :=
  let M := backend (withLog rest)
  let p := some ComputeDType.fp32
  let maxima := M.reduceMax p 1 Bool.true source
  let weights :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source maxima
  M.cast p .real .real (M.binary p .real .add
    (M.reduceMax p 1 Bool.false source (i, PUnit.unit))
    (M.unary p .log (M.reduceSum p 1 Bool.false weights (i, PUnit.unit))))

theorem log_row {rows n : Nat} (rest : Algebra Word) (fits : n ≤ 128)
    (source : Values Word .real [rows, n]) (i : Fin rows) (row : Fin n)
    (reads : ∀ j : Fin n, source (i, j, PUnit.unit) = store32 (logit row.val j.val)) :
    logRow rest source i = store32 finiteScore := by
  let M := backend (withLog rest)
  let p := some ComputeDType.fp32
  let primitive := profile (withSincos (withLog rest))
  have maximum :
      (List.finRange n).foldl (fun a j => maximum32 a (source (i, j, PUnit.unit)).f32)
        negativeInfinity = finiteScore := by
    simpa only [reads, store32] using peak row
  have flat : M.reduceMax p 1 Bool.false source (i, PUnit.unit) = store32 finiteScore :=
    congrArg store32 maximum
  have kept : M.reduceMax p 1 Bool.true source (i, (0 : Fin 1), PUnit.unit) = store32 finiteScore :=
    congrArg store32 maximum
  let weights : Values Word .real [rows, n] :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
      (M.reduceMax p 1 Bool.true source)
  have arithmetic (j : Fin n) : weights (i, j, PUnit.unit) =
      unnormalized (elementary (witnessRest primitive)) p (logit row.val j.val) finiteScore := by
    change M.unary p .exp (M.binary p .real .sub (source (i, j, PUnit.unit))
      (M.reduceMax p 1 Bool.true source (i, (0 : Fin 1), PUnit.unit))) = _
    rw [reads, kept]
    rfl
  have sum : M.reduceSum p 1 Bool.false weights (i, PUnit.unit) = store32 (countWord (activeCount row)) := by
    change store32 ((List.finRange n).foldl
      (fun a j => FP.add .ieeeValue a (weights (i, j, PUnit.unit)).f32) zero32) = _
    simp only [arithmetic]
    exact congrArg store32 (total primitive p fits row)
  change M.cast p .real .real (M.binary p .real .add (M.reduceMax p 1 Bool.false source (i, PUnit.unit))
    (M.unary p .log (M.reduceSum p 1 Bool.false weights (i, PUnit.unit)))) = _
  rw [flat, sum]
  let count : Fin 129 := ⟨activeCount row, Nat.lt_succ_of_le ((active_bound row).trans fits)⟩
  change store32 (FP.add .ieeeValue finiteScore
    ((withLog rest).unary p .log (store32 (countWord count.val))).f32) = _
  rw [log_count rest p count (active_pos row)]
  exact congrArg store32 (added_log (Real.log (count.val : ℝ)))

private def isFinite (w : FP.Value .bf16) : Bool :=
  match w.decode with
  | .finite _ _ => Bool.true
  | _ => Bool.false

private theorem finite_probabilities : ∀ (count : Fin 129) (active : Bool), 0 < count.val →
    isFinite (FP.cast .bf16 .ieeeValue (FP.div .ieeeValue (if active then one32 else zero32)
      (countWord count.val))) = Bool.true := by
  decide +kernel

theorem narrow_finite {n : Nat} (fits : n ≤ 128) (row lane : Fin n) :
    ∃ sign magnitude, (FP.cast .bf16 .ieeeValue (probability row lane)).decode =
      .finite sign magnitude := by
  let count : Fin 129 := ⟨activeCount row, Nat.lt_succ_of_le ((active_bound row).trans fits)⟩
  have finite := finite_probabilities count (decide (lane.val ≤ row.val)) (active_pos row)
  have result : isFinite (FP.cast .bf16 .ieeeValue (probability row lane)) = Bool.true := by
    simpa only [count, probability, weight, decide_eq_true_eq] using finite
  unfold isFinite at result
  generalize (FP.cast .bf16 .ieeeValue (probability row lane)).decode = observed at *
  cases observed <;> simp_all

private theorem probability_zero_product : ∀ (count : Fin 129) (active : Bool), 0 < count.val →
    FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (FP.div .ieeeValue
        (if active then one32 else zero32) (countWord count.val))))
      zero32 = zero32 := by
  decide +kernel

theorem narrow_times_zero {n : Nat} (fits : n ≤ 128) (row lane : Fin n) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (probability row lane)))
      zero32 = zero32 := by
  let count : Fin 129 := ⟨activeCount row, Nat.lt_succ_of_le ((active_bound row).trans fits)⟩
  simpa only [count, probability, weight, decide_eq_true_eq] using
    probability_zero_product count (decide (lane.val ≤ row.val)) (active_pos row)

#axiomsClean active_pos
#axiomsClean active_bound
#axiomsClean peak
#axiomsClean numerator
#axiomsClean total
#axiomsClean normalized
#axiomsClean log_row
#axiomsClean narrow_finite
#axiomsClean narrow_times_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.SegmentRowWords
