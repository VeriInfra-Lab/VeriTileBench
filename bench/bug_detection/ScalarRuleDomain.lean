import VeriTile.Triton.Float.GuardedProgramIO

namespace VeriTile.Bench.ScalarRuleDomain
open VeriTile Triton FP.Structural

/-- Interpret an FP32 word using the same primitive as a typed source constant. -/
def encode {α : Type} (M : Algebra α) (x : FP.Value .fp32) : α := M.fp32Bits ⟨x.bits⟩

/-- Transport the library's operand guards without discarding any FP32 word. -/
def domain {α : Type} (M : Algebra α) : FP.Guarded.Domain α :=
  fun guard operand => ∃ word, FP.Guarded.strictDomain guard word ∧ encode M word = operand

/-- A countermodel must distinguish FP32 words and interpret the entire selected
table with the guard of each atom applied to its designated operands. -/
structure Models {α : Type} [Inhabited α] (rules : Spec.Assumptions FP.GuardedFragment)
    (M : Algebra α) : Prop where
  faithful : Function.Injective (encode M)
  laws : FP.Guarded.Models rules M (domain M)

theorem on_word {α : Type} (M : Algebra α) (faithful : Function.Injective (encode M))
    (guard : FP.GuardKind) (x : FP.Value .fp32) :
    domain M guard (encode M x) ↔ FP.Guarded.strictDomain guard x := by
  constructor
  · rintro ⟨y, hy, eq⟩
    exact faithful eq ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

#axiomsClean on_word
end VeriTile.Bench.ScalarRuleDomain
