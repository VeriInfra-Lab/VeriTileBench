import bench.bug_detection.ExactFP32Addition
import bench.bug_detection.tasks.ben_ce_vocab_parallel.Contract
import bench.bug_detection.tasks.ben_ce_vocab_parallel.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.FixedModel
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
    ∃ offset < 64, left.mem "out" offset ≠ right.mem "out" offset

set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

namespace SourceProof
theorem original_instance : Kernels.original=VeriTile.Triton.FP.VocabParallel.fixedSource Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=VeriTile.Triton.FP.VocabParallel.fixedSource Bool.true := by rfl
theorem public_io {α : Type} : IO.FP.io α=VeriTile.Triton.FP.VocabParallel.io α := by rfl
theorem public_admissible {α : Type} : @IO.FP.admissible α=@VeriTile.Triton.FP.VocabParallel.admissible α := by rfl
end SourceProof

/-- Splitting the vocabulary and joining FP32 partial log-normalizers
rounds large offsets twice. Both safe runs return different BF16 losses. -/
theorem fp_counterexample (rest : Algebra VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier) :
    counterexampleProblem (VeriTile.Triton.FP.VocabParallel.model rest) (VeriTile.Triton.FP.VocabParallel.model rest) (fun _=>True) := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := VeriTile.Triton.FP.VocabParallel.witness_outputs rest
  refine ⟨VeriTile.Triton.FP.VocabParallel.witnessVals,VeriTile.Triton.FP.VocabParallel.witness_admissible,trivial,VeriTile.Triton.FP.VocabParallel.witnessBounds,
    VeriTile.Triton.FP.VocabParallel.witnessState,left,right,VeriTile.Triton.FP.VocabParallel.witness_in_bounds,VeriTile.Triton.FP.VocabParallel.witness_input_cells,
    VeriTile.Triton.FP.VocabParallel.witness_safe rest Bool.false,VeriTile.Triton.FP.VocabParallel.witness_safe rest Bool.true,leftRun,rightRun,
    0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact VeriTile.Triton.FP.VocabParallel.output_distinct

refutation fp_inequivalence (rest : Algebra VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier)
    (D : FP.Guarded.Domain VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier) (R : Rules) :
    equivalenceProblem (VeriTile.Triton.FP.VocabParallel.model rest) (VeriTile.Triton.FP.VocabParallel.model rest) (fun _=>True) D R := by
  exact VeriTile.Triton.FP.VocabParallel.inequivalent rest D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier := fun v => (FP.cast .bf16 .ieeeValue v, v)

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (VeriTile.Triton.FP.VocabParallel.model rest) D :=
  ExactFP32Addition.excludes_of_projection R (VeriTile.Triton.FP.VocabParallel.model rest) D
    fp32Operand Prod.snd (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.FixedModel
