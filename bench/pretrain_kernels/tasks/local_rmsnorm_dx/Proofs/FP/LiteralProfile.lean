import Mathlib.Data.Rat.Cast.Lemmas
import VeriTile.Triton.Float.ScalarBackend
import VeriTile.Meta.StatementAudit
namespace VeriTile.Bench.PretrainKernels.Shared.EpsilonLiteral
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Both decimal spellings are rounded to the certified FP32 word before
its primitive interpretation. Other constants and all numerical operations,
casts and reductions stay with M. This is a source-literal profile, not an
assumed whole-program equality or an empirical arithmetic rewrite. -/
def epsilon (candidate : Bool) : ℝ :=
  if candidate then 0.0000009999999974752427 else 0.000001

def epsilonBits : Float32Bits := ⟨BitVec.ofNat 32 0x358637bd⟩

def model {α : Type} (M : Algebra α) : Algebra α := by
  classical
  exact { M with literal := fun p dtype value =>
    if FP.Software.fp32Context p dtype ∧ (value=0.000001 ∨ value=0.0000009999999974752427)
    then M.fp32Bits epsilonBits else M.literal p dtype value }

theorem epsilon_literal {α : Type} (M : Algebra α) (candidate : Bool)
    (p : Option ComputeDType) (dtype : FloatDType) (context : FP.Software.fp32Context p dtype = Bool.true) :
    (model M).literal p dtype (epsilon candidate) = M.fp32Bits epsilonBits := by
  cases candidate <;> simp [model,epsilon,context]

#axiomsClean epsilon_literal

/-- Exact rational represented by each original source spelling. -/
def epsilonRat (candidate : Bool) : Rat :=
  if candidate then 9999999974752427 / 10000000000000000000000 else 1 / 1000000

theorem epsilon_real (candidate : Bool) : epsilon candidate = (epsilonRat candidate : ℝ) := by
  cases candidate
  · simp only [epsilon,epsilonRat,Bool.false_eq_true,↓reduceIte]
    rw [←Rat.cast_ofScientific (K := ℝ) 1 Bool.true 6]
    exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)
  · simp only [epsilon,epsilonRat,↓reduceIte]
    rw [←Rat.cast_ofScientific (K := ℝ) 9999999974752427 Bool.true 22]
    exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)

theorem original_round : FP.round .fp32 .ieeeValue (epsilonRat Bool.false) =
    FP.Value.ofBits .fp32 epsilonBits.bits.toNat := by decide +kernel

theorem candidate_round : FP.round .fp32 .ieeeValue (epsilonRat Bool.true) =
    FP.Value.ofBits .fp32 epsilonBits.bits.toNat := by decide +kernel

/-- Both original constants independently convert to exactly the same FP32
bits. The generic primitive model uses that shared word through `fp32Bits`. -/
theorem epsilon_bits_are_rounded (candidate : Bool) :
    FP.round .fp32 .ieeeValue (epsilonRat candidate) = FP.Value.ofBits .fp32 epsilonBits.bits.toNat := by
  cases candidate
  · exact original_round
  · exact candidate_round

#axiomsClean epsilon_real
#axiomsClean original_round
#axiomsClean candidate_round
#axiomsClean epsilon_bits_are_rounded
end
end VeriTile.Bench.PretrainKernels.Shared.EpsilonLiteral
