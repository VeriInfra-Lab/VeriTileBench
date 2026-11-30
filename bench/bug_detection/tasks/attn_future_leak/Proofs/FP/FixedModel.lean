import bench.bug_detection.ExactFP32Addition
import bench.bug_detection.tasks.attn_future_leak.Contract
import bench.bug_detection.tasks.attn_future_leak.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.attn_future_leak.FixedModel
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
    ∃ offset < 16*16*128, left.mem "out" offset ≠ right.mem "out" offset

namespace SourceProof
theorem original_instance : Kernels.original=VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.source Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.source Bool.true := by rfl
theorem public_io {α : Type} : IO.FP.io α=VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.io α := by rfl
theorem public_admissible {α : Type} : @IO.FP.admissible α=@VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.admissible α := by rfl
end SourceProof

/-- With finite zero queries and keys, unit values at key row zero and
zero other values, the original causal row-zero softmax selects only key zero.
The candidate admits key one as well. The complete actual programs write BF16
one and one-half at output zero under the same strict FP32/BF16 word model.
All sixteen heads, ordered dots, source masks and casts remain unchanged; full
safe successful executions and canonical input bindings are checked. No extra
input restriction, empirical gate rejection or native backend claim is added. -/
theorem fp_counterexample (rest : Algebra VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier) :
    counterexampleProblem (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model rest) (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model rest) (fun _=>True) := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witness_outputs rest
  refine ⟨VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessVals,trivial,trivial,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessBounds,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witnessState,left,right,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witness_in_bounds,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witness_input_cells,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witness_safe rest Bool.false,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.witness_safe rest Bool.true,leftRun,rightRun,
    0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.output_distinct

refutation fp_inequivalence (rest : Algebra VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier)
    (D : FP.Guarded.Domain VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier) (R : Rules) :
    equivalenceProblem (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model rest) (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model rest) (fun _=>True) D R := by
  exact VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.inequivalent rest D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier := fun v => (FP.cast .bf16 .ieeeValue v, v)

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model rest) D :=
  ExactFP32Addition.excludes_of_projection R (VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model rest) D
    fp32Operand Prod.snd (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.BugDetection.attn_future_leak.FixedModel
