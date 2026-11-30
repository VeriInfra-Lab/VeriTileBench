import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.CausalProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ValueWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.EpilogueWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity positiveInfinity maximum32 unnormalized)
open VeriTile.Triton.FP.NonAbsorbWideScore (model elementary witnessRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

private abbrev witnessScore := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore

/-- The first row has a unit denominator. Its finite score is large enough
that the epilogue's explicit FP32 exponential overflows. -/
def with_log_and_exp (rest : Algebra Word) : Algebra Word :=
  { rest with unary := fun precision op value =>
      match op with
      | .log =>
          if value.f32 = one32 then store32 zero32
          else if value.f32 = positiveInfinity then store32 positiveInfinity
          else rest.unary precision op value
      | .exp =>
          if value.f32 = witnessScore then store32 positiveInfinity
          else rest.unary precision op value
      | _ => rest.unary precision op value }

abbrev backend (rest : Algebra Word) := Model.backend (with_log_and_exp rest)

theorem exp_argument_large : ∃ magnitude : Rat,
    witnessScore.decode = .finite Bool.false magnitude ∧ 65536 < magnitude := by
  let magnitude := match witnessScore.decode with
    | .finite _ value => value
    | _ => 0
  refine ⟨magnitude, ?_, ?_⟩ <;> decide +kernel

/-- The exact exponential lies beyond the finite FP32 range. -/
theorem real_exp_exceeds_fp32 (magnitude : Rat) (large : 65536 < magnitude) :
    (2 : ℝ) ^ (128 : Nat) < Real.exp (magnitude : ℝ) := by
  have expanded : (65536 : ℝ) < (magnitude : ℝ) := by exact_mod_cast large
  have two : (2 : ℝ) < Real.exp 2 := by
    have estimate := Real.add_one_le_exp (2 : ℝ)
    linarith
  have powers : (2 : ℝ) ^ (128 : Nat) < (Real.exp 2) ^ (128 : Nat) :=
    pow_lt_pow_left₀ two (by norm_num) (by decide)
  have scale : (128 : ℝ) * 2 < (magnitude : ℝ) := by linarith
  rw [← Real.exp_nat_mul (2 : ℝ) 128] at powers
  exact powers.trans (Real.exp_lt_exp.mpr scale)
  
theorem log_one (rest : Algebra Word) (precision : Option ComputeDType) :
    (backend rest).unary precision .log (store32 one32) = store32 zero32 := by
  change (if one32 = one32 then store32 zero32
    else if one32 = positiveInfinity then store32 positiveInfinity
    else rest.unary precision .log (store32 one32)) = store32 zero32
  rw [if_pos rfl]

theorem log_positive_infinity (rest : Algebra Word) (precision : Option ComputeDType) :
    (backend rest).unary precision .log (store32 positiveInfinity) = store32 positiveInfinity := by
  change (if positiveInfinity = one32 then store32 zero32
    else if positiveInfinity = positiveInfinity then store32 positiveInfinity
    else rest.unary precision .log (store32 positiveInfinity)) = store32 positiveInfinity
  rw [if_neg (by decide +kernel : positiveInfinity ≠ one32), if_pos rfl]

theorem exp_score (rest : Algebra Word) (precision : Option ComputeDType) :
    (backend rest).unary precision .exp (store32 witnessScore) = store32 positiveInfinity := by
  have controlled : witnessScore ≠ zero32 ∧ witnessScore ≠ negativeInfinity ∧
      witnessScore ≠ positiveInfinity ∧ witnessScore.isNaN = Bool.false := by decide +kernel
  simp [backend, Model.backend, Model.primitive, Model.before_key_width, withKeyWidth, with_log_and_exp,
    model, FP.NonAbsorbWideScore.arithmetic, elementary, FP.FA4MLA.arithmetic, FP.FA4MLA.elementary,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FP.PermuteProbabilityPair.model, store32, witnessRest,
    FP.HD256NonAbsorbScore.projectionRest,
    VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest,
    controlled.1, controlled.2.1, controlled.2.2.1, controlled.2.2.2]

theorem epilogue_rounding :
    FP.add .ieeeValue witnessScore zero32 = witnessScore ∧
    FP.add .ieeeValue positiveInfinity zero32 = positiveInfinity ∧
    FP.sub .ieeeValue witnessScore positiveInfinity = negativeInfinity ∧
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) zero32 = zero32 := by
  decide +kernel

theorem exp_negative_infinity (rest : Algebra Word) (precision : Option ComputeDType) :
    (backend rest).unary precision .exp (store32 negativeInfinity) = store32 zero32 := by
  exact (FP.NonAbsorbWideScore.exact_exps
    (withKeyWidth (Model.before_key_width (with_log_and_exp rest))) precision).2.1

/-- This is the source's scalar logaddexp at the chosen query and head. -/
theorem logaddexp_at_query (rest : Algebra Word) (precision : Option ComputeDType) :
    let M := backend rest
    M.unary precision .log
      (M.binary precision .real .add (M.unary precision .exp (store32 witnessScore))
        (M.unary precision .exp (store32 negativeInfinity))) = store32 positiveInfinity := by
  dsimp only
  rw [exp_score, exp_negative_infinity]
  have sum_to_inf : (backend rest).binary precision .real .add (store32 positiveInfinity) (store32 zero32) =
      store32 positiveInfinity := congrArg store32 epilogue_rounding.2.1
  rw [sum_to_inf, log_positive_infinity]

theorem exp_correction (rest : Algebra Word) (precision : Option ComputeDType) :
    let M := backend rest
    M.unary precision .exp (M.binary precision .real .sub
      (store32 witnessScore) (store32 positiveInfinity)) = store32 zero32 := by
  dsimp only
  have difference : (backend rest).binary precision .real .sub
      (store32 witnessScore) (store32 positiveInfinity) = store32 negativeInfinity :=
    congrArg store32 epilogue_rounding.2.2.1
  rw [difference, exp_negative_infinity]

theorem witness_words_not_negative_infinity :
    witnessScore ≠ negativeInfinity ∧ positiveInfinity ≠ negativeInfinity := by
  decide +kernel

#axiomsClean exp_negative_infinity
#axiomsClean logaddexp_at_query
#axiomsClean exp_correction
#axiomsClean witness_words_not_negative_infinity

/-- The reduction matches the explicit max, exp, sum and log in the source. -/
def logSumExpValue (M : Algebra Word) (source : Values Word .real [rows,128])
    (row : Fin rows) : Word :=
  let p := some ComputeDType.fp32
  let weights := M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
    (M.reduceMax p 1 Bool.true source)
  M.cast p .real .real (M.binary p .real .add
    (M.reduceMax p 1 Bool.false source (row,PUnit.unit))
    (M.unary p .log (M.reduceSum p 1 Bool.false weights (row,PUnit.unit))))

theorem first_row_lse (rest : Algebra Word) {rows : Nat}
    (source : Values Word .real [rows,128]) (row : Fin rows)
    (loads : ∀ lane : Fin 128, source (row,lane,PUnit.unit) = store32 (CausalProbability.score 0 lane)) :
    logSumExpValue (backend rest) source row = store32 witnessScore := by
  let base := withKeyWidth (Model.before_key_width (with_log_and_exp rest))
  let p := some ComputeDType.fp32
  let M := model (witnessRest base)
  have maxRead : (List.finRange 128).foldl
      (fun acc lane => maximum32 acc (source (row,lane,PUnit.unit)).f32) negativeInfinity =
      witnessScore := by
    simpa only [loads, store32] using CausalProbability.peak 0
  have flat : M.reduceMax p 1 Bool.false source (row,PUnit.unit) = store32 witnessScore := by
    change store32 ((List.finRange 128).foldl
      (fun acc lane => maximum32 acc (source (row,lane,PUnit.unit)).f32) negativeInfinity) = _
    exact congrArg store32 maxRead
  have kept : M.reduceMax p 1 Bool.true source (row,(0 : Fin 1),PUnit.unit) = store32 witnessScore := by
    change store32 ((List.finRange 128).foldl
      (fun acc lane => maximum32 acc (source (row,lane,PUnit.unit)).f32) negativeInfinity) = _
    exact congrArg store32 maxRead
  let weights : Values Word .real [rows,128] :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
      (M.reduceMax p 1 Bool.true source)
  have weight (lane : Fin 128) : weights (row,lane,PUnit.unit) =
      unnormalized (elementary (witnessRest base)) p (CausalProbability.score 0 lane) witnessScore := by
    change M.unary p .exp (M.binary p .real .sub (source (row,lane,PUnit.unit))
      (M.reduceMax p 1 Bool.true source (row,(0 : Fin 1),PUnit.unit))) = _
    rw [loads, kept]
    rfl
  have total : M.reduceSum p 1 Bool.false weights (row,PUnit.unit) = store32 one32 := by
    change store32 ((List.finRange 128).foldl
      (fun acc lane => FP.add .ieeeValue acc (weights (row,lane,PUnit.unit)).f32) zero32) = _
    rw [show one32 = CausalProbability.countWord (CausalProbability.activeCount 0) by decide +kernel]
    simpa only [weight] using congrArg store32 (CausalProbability.denominator base p 0)
  change M.cast p .real .real
    (M.binary p .real .add (M.reduceMax p 1 Bool.false source (row,PUnit.unit))
      (M.unary p .log (M.reduceSum p 1 Bool.false weights (row,PUnit.unit)))) = _
  rw [flat, total]
  change M.cast p .real .real
    (M.binary p .real .add (store32 witnessScore) ((backend rest).unary p .log (store32 one32))) = _
  rw [log_one]
  change store32 (FP.add .ieeeValue witnessScore zero32) = _
  rw [epilogue_rounding.1]

#axiomsClean first_row_lse

#axiomsClean exp_argument_large
#axiomsClean real_exp_exceeds_fp32
#axiomsClean log_one
#axiomsClean log_positive_infinity
#axiomsClean exp_score
#axiomsClean epilogue_rounding

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.EpilogueWords
