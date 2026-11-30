import bench.bug_detection.ExactFP32Addition
import bench.bug_detection.tasks.ben_embedding_onehot.Contract
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.BugDetection.ben_embedding_onehot.FixedModel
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

/-- FP equivalence under the displayed input/rule domains and selected primitive models. -/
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
    ∃ offset < 64*2048, left.mem "out" offset ≠ right.mem "out" offset

namespace SourceProof
theorem original_instance : Kernels.original = SourceGraph.source Bool.false := by rfl

theorem candidate_instance : Kernels.candidate = SourceGraph.source Bool.true := by rfl

theorem public_io (α : Type) : IO.FP.io α = SourceGraph.io α := by rfl
end SourceProof

/-- On the unchanged unrestricted BF16 input domain, x is zero everywhere,
weight[0,0] is one and weight[1,0] is NaN. The actual complete original gather
returns BF16 one; the candidate one-hot dot includes zero times NaN and returns
BF16 NaN. Both executions are safe and successful. The explicit software
profile uses genuine BF16/FP32 word casts, stable argmax and ordered FP32 dot;
other primitive fields are unused. This is not a native-backend claim. -/
theorem fp_counterexample (rest : Algebra SourceGraph.Carrier) :
    counterexampleProblem (SourceGraph.model rest) (SourceGraph.model rest) (fun _ => True) := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := SourceGraph.witness_outputs rest
  refine ⟨SourceGraph.witnessVals,trivial,trivial,SourceGraph.witnessBounds,
    SourceGraph.witnessState,left,right,SourceGraph.witness_in_bounds,SourceGraph.witness_input_cells,
    SourceGraph.witness_safe rest Bool.false,SourceGraph.witness_safe rest Bool.true,leftRun,rightRun,
    0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact SourceGraph.output_distinct

/-- The safe full-program output witness refutes the actual declared FP
relation for the unrestricted inputs; no missing rule or failed empirical
gate is used as a refutation. -/
refutation fp_inequivalence (rest : Algebra SourceGraph.Carrier)
    (D : FP.Guarded.Domain SourceGraph.Carrier) (R : Rules) :
    equivalenceProblem (SourceGraph.model rest) (SourceGraph.model rest) (fun _ => True) D R := by
  exact SourceGraph.inequivalent rest D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → SourceGraph.Carrier := Sum.inr

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra SourceGraph.Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain SourceGraph.Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (SourceGraph.model rest) D :=
  ExactFP32Addition.excludes_of_embedding R (SourceGraph.model rest) D
    fp32Operand (by intro x y h; cases h; rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.BugDetection.ben_embedding_onehot.FixedModel
