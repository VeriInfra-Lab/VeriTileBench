import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ModelReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalWeightStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateWeightStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Weights

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

theorem countTimesSquared_at (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (count : Nat) (square : Word)
    (getCount : s.mem input (i / 16 % 4 * 16 + i % 16) = Cell.mk .int (Int.ofNat count))
    (getSquare : s.mem second (i / 16 % 4) = Cell.mk .real square) :
    (countTimesSquaredRun rest rows input second output s).val.mem output i =
      Cell.mk .real (store32 (FP.mul .ieeeValue (integerWord (Int.ofNat count)).f32 square.f32)) := by
  simp only [countTimesSquaredRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [getCount, getSquare, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem divideBatchConstant_at (rest : Algebra Word) (rows : Nat) (output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) :
    (divideBatchConstantRun rest rows output s).val.mem output i =
      Cell.mk .real (store32 (FP.div .ieeeValue (integerWord 1).f32 (integerWord 4).f32)) := by
  simp only [divideBatchConstantRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem originalCoefficientConstant_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (scale : FP.Value .fp32)
    (loaded : s.mem input 0 = Cell.mk .real (store32 scale)) :
    (originalCoefficientConstantRun rest rows input output s).val.mem output i =
      Cell.mk .real (store32 (FP.mul .ieeeValue scale (FP.round .fp32 .ieeeValue (13 / 800)))) := by
  simp only [originalCoefficientConstantRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [loaded, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem applyOriginalCoefficient_at (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (scale product : FP.Value .fp32)
    (getScale : s.mem input 0 = Cell.mk .real (store32 scale))
    (getProduct : s.mem second (i / 16 % 4 * 16 + i % 16) = Cell.mk .real (store32 product)) :
    (applyOriginalCoefficientRun rest rows input second output s).val.mem output i =
      Cell.mk .real (store32 (FP.mul .ieeeValue scale product)) := by
  simp only [applyOriginalCoefficientRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [getScale, getProduct, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem candidateCoefficientConstant_at (rest : Algebra Word) (rows : Nat) (output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) :
    (candidateCoefficientConstantRun rest rows output s).val.mem output i =
      Cell.mk .real (store32 (FP.mul .ieeeValue (integerWord 1).f32 (FP.round .fp32 .ieeeValue (52 / 25)))) := by
  simp only [candidateCoefficientConstantRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem divideCandidateCoefficient_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (scale : FP.Value .fp32)
    (loaded : s.mem input 0 = Cell.mk .real (store32 scale)) :
    (divideCandidateCoefficientRun rest rows input output s).val.mem output i =
      Cell.mk .real (store32 (FP.div .ieeeValue scale (integerWord 4).f32)) := by
  simp only [divideCandidateCoefficientRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [loaded, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem scaleCandidateCoefficient_at (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (scale : FP.Value .fp32) (total : Nat)
    (getScale : s.mem input i = Cell.mk .real (store32 scale))
    (getTotal : s.mem second i = Cell.mk .int (Int.ofNat total)) :
    (scaleCandidateCoefficientRun rest rows input second output s).val.mem output i =
      Cell.mk .real (store32 (FP.div .ieeeValue scale (integerWord (Int.ofNat total)).f32)) := by
  simp only [scaleCandidateCoefficientRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [getScale, getTotal, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

theorem applyCandidateCoefficient_at (rest : Algebra Word) (rows : Nat) (input second output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (scale : FP.Value .fp32) (count : Nat)
    (getScale : s.mem input (i / 16 % 4) = Cell.mk .real (store32 scale))
    (getCount : s.mem second (i / 16 % 4 * 16 + i % 16) = Cell.mk .int (Int.ofNat count)) :
    (applyCandidateCoefficientRun rest rows input second output s).val.mem output i =
      Cell.mk .real (store32 (FP.mul .ieeeValue scale (integerWord (Int.ofNat count)).f32)) := by
  simp only [applyCandidateCoefficientRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try dsimp only
  simp (disch := decide) only [getScale, getCount, Cell.read_same, ComputeDType.eraseDType,
    model_literal_one, model_literal_four, model_literal_weight, model_literal_scaled_weight,
    model_real_mul, model_real_div, store32] <;> rfl

#axiomsClean countTimesSquared_at
#axiomsClean divideBatchConstant_at
#axiomsClean originalCoefficientConstant_at
#axiomsClean applyOriginalCoefficient_at
#axiomsClean candidateCoefficientConstant_at
#axiomsClean divideCandidateCoefficient_at
#axiomsClean scaleCandidateCoefficient_at
#axiomsClean applyCandidateCoefficient_at

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Weights
