import VeriTile.Triton.Float.ScalarArithmeticLaws

namespace VeriTile.Bench.ExactFP32Addition
open VeriTile Triton FP.Structural

def big := FP.Value.ofBits .fp32 0x4b800000  -- 2^24
def one := FP.Value.ofBits .fp32 0x3f800000

/-- The first expression rounds to 2^24 twice. The second adds an exactly
representable 2 to 2^24. -/
theorem distinct :
    FP.add .ieeeValue (FP.add .ieeeValue big one) one ≠
    FP.add .ieeeValue big (FP.add .ieeeValue one one) := by decide +kernel

private theorem assoc {α : Type} [Inhabited α] (R : FP.ScalarArithmetic.Rules)
    (M : Algebra α) (D : FP.Guarded.Domain α) (models : FP.Guarded.Models R.assumptions M D)
    (a u : α) (ha : D .finite a) (hu : D .finite u) :
    FP.ScalarArithmetic.add M (FP.ScalarArithmetic.add M a u) u =
      FP.ScalarArithmetic.add M a (FP.ScalarArithmetic.add M u u) := by
  let state : State α := {
    mem := fun _ _ => .mk .real default
    regs := fun _ _ _ => none
    pids := fun _ => 0
    numPids := fun _ => 1
    undef := fun d _ _ => defaultValue d }
  exact FP.ScalarArithmetic.add_assoc R M D models state a u u ha hu hu

/-- Recover the rounded FP32 component of a composite carrier. -/
theorem excludes_of_projection {α : Type} [Inhabited α] (R : FP.ScalarArithmetic.Rules)
    (M : Algebra α) (D : FP.Guarded.Domain α)
    (put : FP.Value .fp32 → α) (get : α → FP.Value .fp32)
    (roundTrip : ∀ x, get (put x) = x)
    (step : ∀ x y, get (FP.ScalarArithmetic.add M x y) = FP.add .ieeeValue (get x) (get y))
    (ha : D .finite (put big)) (hu : D .finite (put one)) : ¬ FP.Guarded.Models R.assumptions M D := by
  intro models
  have h := congrArg get (assoc R M D models _ _ ha hu)
  exact distinct (by simpa only [step, roundTrip] using h)

/-- Some backends implement FP32 addition on tagged FP32 operands only. -/
theorem excludes_of_embedding {α : Type} [Inhabited α] (R : FP.ScalarArithmetic.Rules)
    (M : Algebra α) (D : FP.Guarded.Domain α) (put : FP.Value .fp32 → α)
    (injective : Function.Injective put)
    (step : ∀ x y, FP.ScalarArithmetic.add M (put x) (put y) = put (FP.add .ieeeValue x y))
    (ha : D .finite (put big)) (hu : D .finite (put one)) : ¬ FP.Guarded.Models R.assumptions M D := by
  intro models
  have h := assoc R M D models _ _ ha hu
  simp only [step] at h
  exact distinct (injective h)

#axiomsClean distinct
#axiomsClean excludes_of_projection
#axiomsClean excludes_of_embedding
end VeriTile.Bench.ExactFP32Addition
