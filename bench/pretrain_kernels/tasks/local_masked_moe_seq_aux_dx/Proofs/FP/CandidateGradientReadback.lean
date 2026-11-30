import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ModelReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateGradientStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Gradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness (roundedCount)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

private theorem candidate_dense_index (i : Nat) (inside : i < 512) :
    i / 16 % 32 * 16 + i % 16 = i := by
  rw [Nat.mod_eq_of_lt (show i / 16 < 32 by omega)]
  exact Nat.div_add_mod' _ _


theorem candidateCoefficient_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (row24 : 384 ≤ i ∧ i < 400) (value : FP.Value .fp32)
    (loaded : s.mem input (48 + i % 16) = Cell.mk .real (store32 value))
    (enabled : s.mem second 24 = Cell.mk .bool Bool.true) :
    (candidateCoefficientRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.mul .ieeeValue value (integerWord 1).f32)) := by
  simp only [candidateCoefficientRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  have row : i / 16 % 32 = 24 := by omega
  have expert : (24 * 16 + i % 16) / 128 % 4 * 16 = 48 := by omega
  simp (disch := decide) only [index, row, expert, loaded, enabled, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateFirstDivide_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (a b : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 a))
    (secondCell : s.mem second (i / 16 % 32) = Cell.mk .real (store32 b)) :
    (candidateFirstDivideRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.div .ieeeValue a b)) := by
  simp only [candidateFirstDivideRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, secondCell, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateSecondDivide_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (a b : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 a))
    (secondCell : s.mem second (i / 16 % 32) = Cell.mk .real (store32 b)) :
    (candidateSecondDivideRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.div .ieeeValue a b)) := by
  simp only [candidateSecondDivideRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, secondCell, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateDirectDivide_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (a b : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 a))
    (secondCell : s.mem second (i / 16 % 32) = Cell.mk .real (store32 b)) :
    (candidateDirectDivideRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.div .ieeeValue a b)) := by
  simp only [candidateDirectDivideRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, secondCell, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateCombine_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (a b : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 a))
    (secondCell : s.mem second (i / 16 % 32) = Cell.mk .real (store32 b)) :
    (candidateCombineRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.add .ieeeValue a b)) := by
  simp only [candidateCombineRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, secondCell, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateNegative_at (rest : Algebra Word) (width : Nat) (input output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (value : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 value)) :
    (candidateNegativeRun rest width input output s).val.mem output i = Cell.mk .real
      (store32 value.neg) := by
  simp only [candidateNegativeRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateNegativeProduct_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (a b : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 a))
    (secondCell : s.mem second i = Cell.mk .real (store32 b)) :
    (candidateNegativeProductRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.mul .ieeeValue a b)) := by
  simp only [candidateNegativeProductRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, secondCell, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateSigmoidBackward_at (rest : Algebra Word) (width : Nat) (input second output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (a sigmoid : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 a))
    (secondCell : s.mem second i = Cell.mk .real (store32 sigmoid)) :
    (candidateSigmoidBackwardRun rest width input second output s).val.mem output i = Cell.mk .real
      (store32 (FP.mul .ieeeValue (FP.mul .ieeeValue a sigmoid)
        (FP.sub .ieeeValue (integerWord 1).f32 sigmoid))) := by
  simp only [candidateSigmoidBackwardRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, secondCell, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

theorem candidateNarrow_at (rest : Algebra Word) (width : Nat) (input output : RegionName)
    (s : State Word) (fit : width ≤ 512) (i : Nat) (inside : i < width) (value : FP.Value .fp32)
    (loaded : s.mem input i = Cell.mk .real (store32 value)) :
    (candidateNarrowRun rest width input output s).val.mem output i = Cell.mk .bf16
      (store16 (FP.cast .bf16 .ieeeValue value)) := by
  simp only [candidateNarrowRun]
  rw [PointwiseScratch.dense_at width output _ _ i inside]
  try dsimp only
  have index := candidate_dense_index i (inside.trans_le fit)
  simp (disch := decide) only [index, loaded, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_one_exact, model_real_mul, model_real_div, model_real_add, model_real_sub,
    model_real_neg, model_store_bf16, store32, Bool.cond_true, if_true] <;> rfl

#axiomsClean candidateCoefficient_at
#axiomsClean candidateFirstDivide_at
#axiomsClean candidateSecondDivide_at
#axiomsClean candidateDirectDivide_at
#axiomsClean candidateCombine_at
#axiomsClean candidateNegative_at
#axiomsClean candidateNegativeProduct_at
#axiomsClean candidateSigmoidBackward_at
#axiomsClean candidateNarrow_at

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Gradient
