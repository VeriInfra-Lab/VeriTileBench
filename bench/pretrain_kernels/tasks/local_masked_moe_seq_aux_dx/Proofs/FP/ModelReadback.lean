import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (roundedCount)

noncomputable section

theorem model_literal_one (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 1.0 = integerWord 1 := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

theorem model_literal_one_exact (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real (1 : ℝ) = integerWord 1 := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

theorem model_literal_four (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 4.0 = integerWord 4 := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

theorem model_literal_weight (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 0.01625 = store32 (FP.round .fp32 .ieeeValue (13 / 800)) := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

theorem model_literal_scaled_weight (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 2.08 = store32 (FP.round .fp32 .ieeeValue (52 / 25)) := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

theorem model_real_mul (rest : Algebra Word) (p : Option ComputeDType) (a b : Word)
    (fp32 : p ≠ some .fp64) :
    (model rest).binary p .real .mul a b = store32 (FP.mul .ieeeValue a.f32 b.f32) := by
  simp [model, arithmeticModel, withWitnessSigmoid, PermuteProbabilityPair.model, fp32]

theorem model_real_div (rest : Algebra Word) (p : Option ComputeDType) (a b : Word)
    (fp32 : p ≠ some .fp64) :
    (model rest).binary p .real .div a b = store32 (FP.div .ieeeValue a.f32 b.f32) := by
  simp [model, arithmeticModel, withWitnessSigmoid, PermuteProbabilityPair.model, fp32]

theorem model_real_add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word)
    (fp32 : p ≠ some .fp64) :
    (model rest).binary p .real .add a b = store32 (FP.add .ieeeValue a.f32 b.f32) := by
  simp [model, arithmeticModel, withWitnessSigmoid, PermuteProbabilityPair.model, fp32]

theorem model_real_sub (rest : Algebra Word) (p : Option ComputeDType) (a b : Word)
    (fp32 : p ≠ some .fp64) :
    (model rest).binary p .real .sub a b = store32 (FP.sub .ieeeValue a.f32 b.f32) := by
  simp [model, arithmeticModel, withWitnessSigmoid, PermuteProbabilityPair.model, fp32]

theorem model_real_neg (rest : Algebra Word) (p : Option ComputeDType) (a : Word) :
    (model rest).unary p (.neg .real) a = store32 a.f32.neg := rfl

theorem model_store_bf16 (rest : Algebra Word) (p : Option ComputeDType) (x : FP.Value .fp32) :
    (model rest).cast p .real .bf16 (store32 x) = store16 (FP.cast .bf16 .ieeeValue x) := by
  rfl

theorem integer_one_fp32 : (integerWord 1).f32 =
    VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness.one := by
  decide +kernel

theorem integer_count_fp32 (count : Nat) (small : count ≤ 72) :
    (integerWord (Int.ofNat count)).f32 = roundedCount .fp32 count := by
  interval_cases count <;> decide +kernel

#axiomsClean model_literal_one
#axiomsClean model_literal_one_exact
#axiomsClean model_literal_four
#axiomsClean model_literal_weight
#axiomsClean model_literal_scaled_weight
#axiomsClean model_real_mul
#axiomsClean model_real_div
#axiomsClean model_real_add
#axiomsClean model_real_sub
#axiomsClean model_real_neg
#axiomsClean model_store_bf16
#axiomsClean integer_one_fp32
#axiomsClean integer_count_fp32

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward
