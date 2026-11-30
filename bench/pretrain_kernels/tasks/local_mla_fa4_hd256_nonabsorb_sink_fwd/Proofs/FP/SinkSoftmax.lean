import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmax
open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.FA4MLA
open VeriTile.Triton.FP.NonAbsorbWideScore
  (witnessRest firstProbability old_peak old_exp old_denominator
    exact_exps attention_scores nan_propagation)
open VeriTile.Triton.FP.HD256NonAbsorbScore
  (scaledHDScore wideHDFirstRow hd_peak hd_exp hd_denominator)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceMax reduceSum reduceIndex)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def rowValue (rest : Algebra Word) (source : Values Word .real [rows,lanes])
    (row : Fin rows) (selected : Word) : Word :=
  let p := some ComputeDType.fp32
  let M := model rest
  M.cast p .real .real (M.binary p .real .div
    (M.unary p .exp (M.binary p .real .sub selected (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
    (M.reduceSum p 1 Bool.false
      (M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
        (M.reduceMax p 1 Bool.true source)) (row,PUnit.unit)))

theorem row_value (rest : Algebra Word) {rows lanes : Nat} (source : Values Word .real [rows,lanes])
    (row : Fin rows) (logits : Fin lanes→FP.Value .fp32) (chosen : Fin lanes)
    (reads : ∀ j : Fin lanes, source (row,j,PUnit.unit)=store32 (logits j))
    (peak denominator : FP.Value .fp32)
    (maxima : (List.finRange lanes).foldl (fun acc j=>maximum32 acc (logits j)) negativeInfinity=peak)
    (sum : (List.finRange lanes).foldl (fun acc j=>FP.add .ieeeValue acc
      (unnormalized rest (some .fp32) (logits j) peak).f32) zero32=denominator) :
    rowValue rest source row (store32 (logits chosen)) =
      store32 (FP.div .ieeeValue (unnormalized rest (some .fp32) (logits chosen) peak).f32 denominator) := by
  let p := some ComputeDType.fp32
  let M := model rest
  have maximum_read :
      (List.finRange lanes).foldl (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32)
        negativeInfinity=peak := by
    simpa only [reads,store32] using maxima
  have flat : M.reduceMax p 1 Bool.false source (row,PUnit.unit)=store32 peak := by
    change store32 ((List.finRange lanes).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  have kept : M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)=store32 peak := by
    change store32 ((List.finRange lanes).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  let weights : Values Word .real [rows,lanes] :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
      (M.reduceMax p 1 Bool.true source)
  have weight (j : Fin lanes) : weights (row,j,PUnit.unit)=unnormalized rest p (logits j) peak := by
    change M.unary p .exp (M.binary p .real .sub (source (row,j,PUnit.unit))
      (M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)))=_
    rw [reads,kept]
    rfl
  have total : M.reduceSum p 1 Bool.false weights (row,PUnit.unit)=store32 denominator := by
    change store32 ((List.finRange lanes).foldl
      (fun acc j=>FP.add .ieeeValue acc (weights (row,j,PUnit.unit)).f32) zero32)=_
    simp only [weight]
    exact congrArg store32 sum
  unfold rowValue
  change M.cast p .real .real
    (M.binary p .real .div (M.unary p .exp (M.binary p .real .sub
      (store32 (logits chosen)) (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
      (M.reduceSum p 1 Bool.false weights (row,PUnit.unit))) = _
  rw [flat,total]
  rfl

private theorem fold_with_last {α : Type} (n : Nat) (step : α → Fin (n+1) → α) (init : α) :
    (List.finRange (n+1)).foldl step init =
      step ((List.finRange n).foldl (fun a j => step a j.castSucc) init) (Fin.last n) := by
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  rfl

/-- The last column is the additional masked sink. -/
def originalLogit (j : Fin 129) : FP.Value .fp32 :=
  if j.val < 128 then positiveInfinity else negativeInfinity

def candidateLogit (j : Fin 129) : FP.Value .fp32 :=
  if j.val = 0 then scaledHDScore else negativeInfinity

private theorem original_front (j : Fin 128) : originalLogit j.castSucc = positiveInfinity := by
  exact if_pos j.isLt

private theorem original_last : originalLogit (Fin.last 128) = negativeInfinity := by
  exact if_neg (by decide)

private theorem candidate_front (j : Fin 128) : candidateLogit j.castSucc = wideHDFirstRow j := rfl

private theorem candidate_last : candidateLogit (Fin.last 128) = negativeInfinity := by
  exact if_neg (by decide)

theorem original_peak :
    (List.finRange 129).foldl (fun a j => maximum32 a (originalLogit j)) negativeInfinity =
      positiveInfinity := by
  rw [fold_with_last 128]
  simp only [original_front, old_peak, original_last]
  decide +kernel

theorem candidate_peak :
    (List.finRange 129).foldl (fun a j => maximum32 a (candidateLogit j)) negativeInfinity =
      scaledHDScore := by
  rw [fold_with_last 128]
  simp only [candidate_front, hd_peak, candidate_last]
  decide +kernel

private theorem original_masked_exp (rest : Algebra Word) (p : Option ComputeDType) :
    unnormalized (NonAbsorbWideScore.elementary (witnessRest rest)) p negativeInfinity positiveInfinity = store32 zero32 := by
  change (NonAbsorbWideScore.model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue negativeInfinity positiveInfinity)) = _
  have shifted : FP.sub .ieeeValue negativeInfinity positiveInfinity = negativeInfinity := by decide +kernel
  rw [shifted]
  exact (exact_exps rest p).2.1

private theorem candidate_masked_exp (rest : Algebra Word) (p : Option ComputeDType) :
    unnormalized (NonAbsorbWideScore.elementary (witnessRest rest)) p negativeInfinity scaledHDScore = store32 zero32 := by
  change (NonAbsorbWideScore.model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue negativeInfinity scaledHDScore)) = _
  have shifted : FP.sub .ieeeValue negativeInfinity scaledHDScore = negativeInfinity := by decide +kernel
  rw [shifted]
  exact (exact_exps rest p).2.1

theorem original_total (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 129).foldl (fun a j => FP.add .ieeeValue a
      (unnormalized (NonAbsorbWideScore.elementary (witnessRest rest)) p (originalLogit j) positiveInfinity).f32)
      zero32 = nan32 := by
  rw [fold_with_last 128]
  simp only [original_front, old_denominator, original_last, original_masked_exp, store32]
  decide +kernel

theorem candidate_total (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 129).foldl (fun a j => FP.add .ieeeValue a
      (unnormalized (NonAbsorbWideScore.elementary (witnessRest rest)) p (candidateLogit j) scaledHDScore).f32)
      zero32 = one32 := by
  rw [fold_with_last 128]
  simp only [candidate_front, hd_denominator, candidate_last, candidate_masked_exp, store32]
  decide +kernel

theorem original_probability {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,129])
    (row : Fin rows) (j : Fin 128)
    (read : ∀ k : Fin 129, src (row,k,PUnit.unit) = store32 (originalLogit k)) :
    rowValue (NonAbsorbWideScore.elementary (witnessRest rest)) src row (store32 positiveInfinity) = store32 nan32 := by
  have out := row_value (NonAbsorbWideScore.elementary (witnessRest rest)) src row originalLogit j.castSucc
    read positiveInfinity nan32 original_peak (original_total rest _)
  rw [original_front, old_exp] at out
  exact out.trans (congrArg store32 nan_propagation.2.2.1)

theorem original_probability_all {rows : Nat} (rest : Algebra Word)
    (src : Values Word .real [rows,129]) (row : Fin rows) (j : Fin 129)
    (read : ∀ k : Fin 129, src (row,k,PUnit.unit) = store32 (originalLogit k)) :
    rowValue (NonAbsorbWideScore.elementary (witnessRest rest)) src row (store32 (originalLogit j)) =
      store32 nan32 := by
  by_cases front : j.val < 128
  · let chosen : Fin 128 := ⟨j.val,front⟩
    rw [originalLogit, if_pos front]
    exact original_probability rest src row chosen read
  · have last : originalLogit j = negativeInfinity := if_neg front
    have result := row_value (NonAbsorbWideScore.elementary (witnessRest rest)) src row originalLogit j
      read positiveInfinity nan32 original_peak (original_total rest _)
    rw [last, original_masked_exp] at result
    have divided : FP.div .ieeeValue zero32 nan32 = nan32 := by decide +kernel
    exact (congrArg (rowValue (NonAbsorbWideScore.elementary (witnessRest rest)) src row)
      (congrArg store32 last)).trans (result.trans (congrArg store32 divided))

theorem candidate_probability {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,129])
    (row : Fin rows) (j : Fin 128)
    (read : ∀ k : Fin 129, src (row,k,PUnit.unit) = store32 (candidateLogit k)) :
    rowValue (NonAbsorbWideScore.elementary (witnessRest rest)) src row (store32 (wideHDFirstRow j)) =
      store32 (firstProbability j) := by
  have out := row_value (NonAbsorbWideScore.elementary (witnessRest rest)) src row candidateLogit j.castSucc
    read scaledHDScore one32 candidate_peak (candidate_total rest _)
  rw [candidate_front, hd_exp] at out
  by_cases atZero : j.val = 0
  · rw [firstProbability, if_pos atZero] at out ⊢
    exact out.trans (congrArg store32 attention_scores.2.2.2.2.2.2.2.2.2)
  · rw [firstProbability, if_neg atZero] at out ⊢
    exact out.trans (congrArg store32 attention_scores.2.2.2.2.2.2.2.2.1)

#axiomsClean original_peak
#axiomsClean candidate_peak
#axiomsClean original_total
#axiomsClean candidate_total
#axiomsClean original_probability
#axiomsClean original_probability_all
#axiomsClean candidate_probability

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmax
