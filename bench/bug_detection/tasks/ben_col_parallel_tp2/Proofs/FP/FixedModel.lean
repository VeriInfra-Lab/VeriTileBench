import bench.bug_detection.tasks.ben_col_parallel_tp2.Contract
import bench.bug_detection.tasks.ben_col_parallel_tp2.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.ben_col_parallel_tp2.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open FP.Structural
open scoped VeriTile.Spec

abbrev Rules := Spec.Assumptions FP.GuardedFragment

/-- Primitive numerical models are explicit. No whole-program callback runs. -/
def original {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

def candidate {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

def inequivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  ¬ equivalenceProblem M N Allowed D R

/-- An exact output/interface mismatch is separate from refuting ≡[R]. -/
def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < 16*2048, left.mem "out" offset ≠ right.mem "out" offset

namespace SourceProof
theorem original_instance : Kernels.original = SourceGraph.source Bool.false := by rfl

theorem candidate_instance : Kernels.candidate = SourceGraph.source Bool.true := by rfl

theorem public_io (α : Type) : IO.FP.io α = SourceGraph.io α := by rfl
end SourceProof

/-- The full original and two-shard candidate have identical typed outputs,
successful safe executions and complete exterior frames in the displayed
ordered BF16/FP32 dot software model. All primitive casts, products and additions
remain supplied by M; only the per-cell dot reduction order is fixed. No native
backend conformance, dot reassociation or empirical numerical law is asserted. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem (SourceGraph.model M) (SourceGraph.model M) Allowed D R := by
  exact SourceGraph.equivalent M (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.BugDetection.ben_col_parallel_tp2.FixedModel
