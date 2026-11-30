import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSoftmax

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (wideFirstRow firstProbability witnessRest elementary new_peak new_exp new_denominator model exact_exps)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity maximum32 unnormalized)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
attribute [local irreducible] List.finRange
abbrev scoreValue := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore

private theorem fold_last {α : Type} (n : Nat) (step : α → Fin (n + 1) → α) (init : α) :
    (List.finRange (n + 1)).foldl step init =
      step ((List.finRange n).foldl (fun a j => step a j.castSucc) init) (Fin.last n) := by
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  rfl

/-- The first causal row has one retained logit, followed by masked entries
and the negatively infinite sink selected by the witness. -/
def logits (j : Fin 129) : FP.Value .fp32 :=
  if j.val = 0 then scoreValue else negativeInfinity

private theorem front (j : Fin 128) : logits j.castSucc = wideFirstRow j := rfl

private theorem last_logit : logits (Fin.last 128) = negativeInfinity :=
  if_neg (by decide)

theorem peak :
    (List.finRange 129).foldl (fun a j => maximum32 a (logits j)) negativeInfinity =
      scoreValue := by
  rw [fold_last 128]
  simp only [front, new_peak, last_logit]
  decide +kernel

private theorem sink_exp (rest : Algebra Word) (p : Option ComputeDType) :
    unnormalized (elementary (witnessRest rest)) p negativeInfinity scoreValue = store32 zero32 := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue negativeInfinity scoreValue)) = _
  have shifted : FP.sub .ieeeValue negativeInfinity scoreValue = negativeInfinity := by
    decide +kernel
  rw [shifted]
  exact (exact_exps rest p).2.1

theorem total (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 129).foldl (fun a j => FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (logits j) scoreValue).f32) zero32 =
      one32 := by
  rw [fold_last 128]
  simp only [front, new_denominator, last_logit, sink_exp, store32]
  decide +kernel

open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmax (rowValue row_value)

theorem first_row {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows, 129])
    (row : Fin rows) (j : Fin 128)
    (reads : ∀ k : Fin 129, src (row, k, PUnit.unit) = store32 (logits k)) :
    rowValue (elementary (witnessRest rest)) src row (store32 (wideFirstRow j)) =
      store32 (firstProbability j) := by
  have result := row_value (elementary (witnessRest rest)) src row logits j.castSucc reads
    scoreValue one32 peak (total rest _)
  rw [front, new_exp] at result
  by_cases atZero : j.val = 0
  · rw [firstProbability, if_pos atZero] at result ⊢
    exact result.trans (congrArg store32 (by decide +kernel))
  · rw [firstProbability, if_neg atZero] at result ⊢
    exact result.trans (congrArg store32 (by decide +kernel))

#axiomsClean peak
#axiomsClean total
#axiomsClean first_row

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkProbability
