import VeriTile.Triton.Float.GuardedProgramIO

namespace VeriTile.Triton.FP.Structural.ProgramIO.GuardedProgram
open VeriTile Triton FP.Structural
open scoped VeriTile.Spec

variable {α : Type} [Inhabited α] {io : ProgramIO α α}
  {allowed : io.Inputs→Prop} {domain : FP.Guarded.Domain α}

private theorem structural_runs (p q : GuardedProgram io allowed domain)
    (proof : Equivalent p q) (vals : io.Inputs) (permit : allowed vals)
    (bounds : RegionName→Nat) (bounded : io.InBounds bounds vals)
    (initial : State α) (inputs : io.InputCells vals initial) :
    ∃ x y, runSchedule p.jobs initial=some x ∧ runSchedule q.jobs initial=some y := by
  obtain ⟨_,_,x,y,left,right,_,_,_⟩ := proof vals permit bounds bounded initial inputs
  exact ⟨x,y,left,right⟩

/-- A derivation that changes the invocation context must have an execution
witness at both ends. The rules for identical contexts can relate a program
to itself even when that program fails. -/
theorem equal_context_or_successful_launches (p q : GuardedProgram io allowed domain)
    (R : Spec.Assumptions FP.GuardedFragment)
    (proof : p ≡[R] q) (vals : io.Inputs) (permit : allowed vals)
    (bounds : RegionName→Nat) (bounded : io.InBounds bounds vals)
    (initial : State α) (inputs : io.InputCells vals initial) :
    p=q ∨ (∃ x y, runSchedule p.jobs initial=some x ∧ runSchedule q.jobs initial=some y) := by
  have derivation := proof.derivation
  change Spec.ProgramDerivation (fun p q => Equivalent p q) R p q at derivation
  clear proof
  induction derivation with
  | refl p => exact Or.inl rfl
  | «syntax» _ context _ => exact Or.inl context
  | structural _ step => exact Or.inr (structural_runs _ _ step vals permit bounds bounded initial inputs)
  | numerical _ step => exact Or.inr (structural_runs _ _ step.2.2 vals permit bounds bounded initial inputs)
  | symm _ inverse =>
    rcases inverse with equal | ⟨x,y,rx,ry⟩
    · exact Or.inl equal.symm
    · exact Or.inr ⟨y,x,ry,rx⟩
  | trans _ _ left right =>
    rcases left with equal | ⟨x,y,rx,ry⟩
    · subst_vars
      exact right
    · rcases right with equal | ⟨_,z,_,rz⟩
      · subst_vars
        exact Or.inr ⟨x,y,rx,ry⟩
      · exact Or.inr ⟨x,z,rx,rz⟩

#axiomsClean equal_context_or_successful_launches
end VeriTile.Triton.FP.Structural.ProgramIO.GuardedProgram
