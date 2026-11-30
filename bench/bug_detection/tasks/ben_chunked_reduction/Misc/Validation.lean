import bench.bug_detection.tasks.ben_chunked_reduction.Correct
import bench.bug_detection.tasks.ben_chunked_reduction.FPEquiv
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.WordWitness
import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.StrictMaximum

namespace VeriTile.Bench.BugDetection.ben_chunked_reduction
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open scoped VeriTile.Triton.LogicalScheduledKernelIO

example : correctnessProblem = Spec.Real (IO.realIO ⊨ Contract.output) := rfl
example : IO.core.nIn = 2 := rfl
example : IO.core.oarity (0 : Fin 1) = 32768 := rfl
example : IO.inputs.symm ∘ IO.inputs = id := Equiv.symm_comp_self _

open FP.Structural FP.Equational
variable {α : Type} [Inhabited α]

private def rejected : Admitted.Program :=
  ⟨.mk [] [] [.effectMarker "tl.async_wait"]⟩

private theorem rejected_run (M : Algebra α) (plans : Schedules) (s : State α) :
    (rejected.job M plans).run s = none := by
  simp [rejected, Admitted.Program.job, Invocation.run, FP.Structural.exec, run, step]

/-- This replacement always fails. Excluding its equivalence requires exactly
a shared model and a legal execution input, including the intermediate guards. -/
theorem rejected_iff_no_input (R : Rules) :
    Admitted.ExecutionUnder R.assumptions original rejected ↔
      ¬ ∃ (α : Type) (_inst : Inhabited α) (M : Algebra α) (D : FP.Guarded.Domain α),
        FP.Guarded.Models R.assumptions M D ∧
        ∃ (plans : Schedules) (vals : (IO.FP.io α).Inputs), IO.FP.admissible vals ∧
          ∃ (bounds : RegionName → Nat) (s : State α),
            (IO.FP.io α).InBounds bounds vals ∧ (IO.FP.io α).InputCells vals s ∧
            ChunkPlan.FiniteOperands M D plans s := by
  constructor
  · rintro equiv ⟨α, _, M, D, models, plans, vals, legal, bounds, s, backed, typed, finite⟩
    obtain ⟨_, _, _, _, _, ran, _⟩ := equiv α M D models plans vals legal bounds backed s typed finite
    simp [rejected_run] at ran
  · intro empty α inst M D models plans vals legal bounds backed s typed finite
    exact (empty ⟨α, inst, M, D, models, plans, vals, legal, bounds, s, backed, typed, finite⟩).elim

theorem all_replacements_iff_rejected (R : Rules) :
    (∀ k : ComputeKernel, Admitted.ExecutionUnder R.assumptions original ⟨k⟩) ↔
      Admitted.ExecutionUnder R.assumptions original rejected := by
  constructor
  · exact fun all => all rejected.kernel
  · intro h k α inst M D models plans vals legal bounds backed s typed finite
    exact ((rejected_iff_no_input R).mp h
      ⟨α, inst, M, D, models, plans, vals, legal, bounds, s, backed, typed, finite⟩).elim

/-- The failing replacement cannot execute on the legal word-model input. -/
theorem rejected_not_equivalent (R : Rules) :
    ¬ Admitted.ExecutionUnder R.assumptions original rejected := by
  intro h
  obtain ⟨models, _, legal, bounds, cells, finite⟩ := WordWitness.nonvacuity R seededSchedules
  exact (rejected_iff_no_input R).mp h
    ⟨WordWitness.Number, inferInstance, WordWitness.backend, WordWitness.domain, models,
      seededSchedules, WordWitness.vals, legal, FP.ChunkedReduction.witnessBounds,
      WordWitness.initial, bounds, cells, finite⟩

#axiomsClean rejected_not_equivalent
#axiomsClean rejected_iff_no_input
#axiomsClean all_replacements_iff_rejected
end
end VeriTile.Bench.BugDetection.ben_chunked_reduction
