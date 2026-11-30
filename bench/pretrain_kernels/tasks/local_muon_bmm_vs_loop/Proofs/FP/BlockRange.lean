import VeriTile.Meta.StatementAudit
import VeriTile.Triton.Float.StructuralSafety

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.BlockRange

open VeriTile Triton FP.Structural

def Outside (region : RegionName) (width start stop : Nat) (r : RegionName) (i : Nat) : Prop :=
  r ≠ region ∨ i < start * width ∨ stop * width ≤ i

def Frame {α : Type} (region : RegionName) (width start stop : Nat) (s t : State α) : Prop :=
  ∀ r i, Outside region width start stop r i → t.mem r i = s.mem r i

/-- Each iteration writes one contiguous block and preserves the input for the next iteration. -/
theorem run {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (register : RegName) (body : List ComputeStmt) (target : RegionName)
    (width stop : Nat) (expected : Nat → Fin width → Cell α)
    (invariant : State α → Prop)
    (stepper : ∀ cur s, cur < stop → invariant s →
      ∃ t, FP.Structural.run M body (s.setReg register .nat [] (fun _ => cur)) = some t ∧
        Safety.traceSafeList M bounds body (s.setReg register .nat [] (fun _ => cur)) ∧
        invariant t ∧ Frame target width cur (cur + 1) s t ∧
        ∀ i, t.mem target (cur * width + i.val) = expected cur i)
    (cur : Nat) (inside : cur ≤ stop) (s : State α) (ready : invariant s) :
    ∃ t, FP.Structural.range M register cur stop 1 body s = some t ∧
      Safety.rangeSafe M bounds register cur stop 1 body s ∧
      invariant t ∧ Frame target width cur stop s t ∧
      ∀ j, cur ≤ j → j < stop → ∀ i, t.mem target (j * width + i.val) = expected j i := by
  by_cases more : cur < stop
  · obtain ⟨u, ran, safe, next, firstFrame, written⟩ := stepper cur s more ready
    obtain ⟨t, tail, tailSafe, done, tailFrame, words⟩ :=
      run M bounds register body target width stop expected invariant stepper
        (cur + 1) (by omega) u next
    refine ⟨t, ?_, ?_, done, ?_, ?_⟩
    · rw [range.eq_1]
      simp [more, ran, tail]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero, if_false, more, if_true, ran]
      exact ⟨safe, tailSafe⟩
    · intro r i outside
      rcases outside with region | before | after
      · exact (tailFrame r i (Or.inl region)).trans (firstFrame r i (Or.inl region))
      · have beforeTail := before.trans_le (Nat.mul_le_mul_right width (Nat.le_succ cur))
        exact (tailFrame r i (Or.inr (Or.inl beforeTail))).trans
          (firstFrame r i (Or.inr (Or.inl before)))
      · have afterHead := (Nat.mul_le_mul_right width (Nat.succ_le_of_lt more)).trans after
        exact (tailFrame r i (Or.inr (Or.inr after))).trans
          (firstFrame r i (Or.inr (Or.inr afterHead)))
    · intro j lower upper i
      rcases Nat.eq_or_lt_of_le lower with equal | later
      · subst j
        have beforeTail : cur * width + i.val < (cur + 1) * width := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left i.isLt _
        exact (tailFrame target _ (Or.inr (Or.inl beforeTail))).trans (written i)
      · exact words j (by omega) upper i
  · obtain rfl : cur = stop := by omega
    refine ⟨s, ?_, ?_, ready, fun _ _ _ => rfl, ?_⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
    · intro j lower upper
      omega
termination_by stop - cur
decreasing_by omega

#axiomsClean run

end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.BlockRange
