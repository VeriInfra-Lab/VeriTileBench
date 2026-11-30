import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScaleStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Scale

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section

attribute [local irreducible] TileShape.allIndices
set_option maxRecDepth 14000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

local instance : DecidableEq Word := fun a b =>
  decidable_of_iff (a.bf = b.bf ∧ a.f32 = b.f32 ∧ a.binary64 = b.binary64) (by
    cases a
    cases b
    simp [Word.mk.injEq])

private theorem literalOne (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 1.0 = integerWord 1 := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

private theorem literalTwo (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 2.0 = integerWord 2 := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

private theorem literalEight (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 8.0 = integerWord 8 := by
  norm_num [model, arithmeticModel, withWitnessSigmoid, literalModel]

private theorem binary64_result (rest : Algebra Word) (op : Binary) (x y z : Word)
    (computed : binary64 op x y = some z) :
    (model rest).binary (some .fp64) .real op x y = z := by
  simp [model, arithmeticModel, withWitnessSigmoid, computed]

def inverseSix : Word := (binary64 .div (integerWord 1) (integerWord 6)).getD (integerWord 0)
def scaledSix : Word := (binary64 .mul inverseSix (integerWord 8)).getD (integerWord 0)
def squaredSix : Word := (binary64 .mul scaledSix scaledSix).getD (integerWord 0)

theorem toBinary64_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (value : Int)
    (stored : s.mem input i = Cell.mk .int value) :
    (toBinary64Run rest rows input output s).val.mem output i =
      Cell.mk .real (integerWord value) := by
  simp only [toBinary64Run]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  rw [stored, Cell.read_same]
  rfl

theorem halveCount_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .real (integerWord 12)) :
    (halveCountRun rest rows input output s).val.mem output i =
      Cell.mk .real (integerWord 6) := by
  simp only [halveCountRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rw [literalTwo, binary64_result rest .div (integerWord 12) (integerWord 2)
    (integerWord 6) (by decide +kernel)]

theorem clampCount_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .real (integerWord 6)) :
    (clampCountRun rest rows input output s).val.mem output i =
      Cell.mk .real (integerWord 6) := by
  simp only [clampCountRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rw [literalOne, binary64_result rest .max (integerWord 6) (integerWord 1)
    (integerWord 6) (by decide +kernel)]

theorem reciprocal_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .real (integerWord 6)) :
    (reciprocalRun rest rows input output s).val.mem output i =
      Cell.mk .real (inverseSix) := by
  simp only [reciprocalRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rw [literalOne, binary64_result rest .div (integerWord 1) (integerWord 6)
    inverseSix (by decide +kernel)]

theorem scaleReciprocal_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .real (inverseSix)) :
    (scaleReciprocalRun rest rows input output s).val.mem output i =
      Cell.mk .real (scaledSix) := by
  simp only [scaleReciprocalRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rw [literalEight, binary64_result rest .mul inverseSix (integerWord 8)
    scaledSix (by decide +kernel)]

theorem squareReciprocal_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .real (scaledSix)) :
    (squareReciprocalRun rest rows input output s).val.mem output i =
      Cell.mk .real (squaredSix) := by
  simp only [squareReciprocalRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rw [binary64_result rest .mul scaledSix scaledSix squaredSix (by decide +kernel)]

theorem halveInteger_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .int (12)) :
    (halveIntegerRun rest rows input output s).val.mem output i =
      Cell.mk .int (6) := by
  simp only [halveIntegerRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rfl

theorem clampInteger_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .int (6)) :
    (clampIntegerRun rest rows input output s).val.mem output i =
      Cell.mk .int (6) := by
  simp only [clampIntegerRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rfl

theorem squareInteger_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .int (6)) :
    (squareIntegerRun rest rows input output s).val.mem output i =
      Cell.mk .int (36) := by
  simp only [squareIntegerRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rfl

theorem doubleInteger_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows)
    (stored : s.mem input i = Cell.mk .int (36)) :
    (doubleIntegerRun rest rows input output s).val.mem output i =
      Cell.mk .int (72) := by
  simp only [doubleIntegerRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]
  rfl

theorem narrowScale_at (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (i : Nat) (inside : i < rows) (value : Word)
    (stored : s.mem input i = Cell.mk .real value) :
    (narrowScaleRun rest rows input output s).val.mem output i = Cell.mk .real value := by
  simp only [narrowScaleRun]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  dsimp only
  simp only [stored, ComputeDType.eraseDType, Cell.read_same]

#axiomsClean halveCount_at
#axiomsClean clampCount_at
#axiomsClean reciprocal_at
#axiomsClean scaleReciprocal_at
#axiomsClean squareReciprocal_at
#axiomsClean halveInteger_at
#axiomsClean clampInteger_at
#axiomsClean squareInteger_at
#axiomsClean doubleInteger_at
#axiomsClean narrowScale_at
#axiomsClean toBinary64_at

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Scale
