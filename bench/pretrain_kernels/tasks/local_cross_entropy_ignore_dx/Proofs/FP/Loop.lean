import VeriTile.Triton.Float.StructuralSafety

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
noncomputable section

theorem one_range {α : Type} [Inhabited α] (m : Algebra α) (idx : RegName)
    (body : List ComputeStmt) (s : State α) :
    range m idx 0 1 1 body s=run m body (s.setReg idx .nat [] (fun _=>0)) := by
  rw [range.eq_1]
  simp only [Nat.one_ne_zero,if_neg,Nat.zero_lt_one,if_pos]
  cases run m body (s.setReg idx .nat [] (fun _=>0)) with
  | none => rfl
  | some t =>
    simp only [bind,Option.bind,Nat.zero_add]
    rw [range.eq_1]
    simp

theorem one_range_safe {α : Type} [Inhabited α] (m : Algebra α) (bounds : RegionName → Nat)
    (idx : RegName) (body : List ComputeStmt) (s : State α) :
    Safety.rangeSafe m bounds idx 0 1 1 body s =
      Safety.traceSafeList m bounds body (s.setReg idx .nat [] (fun _=>0)) := by
  rw [Safety.rangeSafe.eq_1]
  simp only [Nat.one_ne_zero,if_neg,Nat.zero_lt_one,if_pos]
  have stop : ∀ t, Safety.rangeSafe m bounds idx (0+1) 1 1 body t := by
    intro t
    rw [Safety.rangeSafe.eq_1]
    simp
  cases run m body (s.setReg idx .nat [] (fun _=>0)) with
  | none => simp
  | some t => simp [stop t]

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
