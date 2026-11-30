import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Contract
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 50000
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

open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace SourceProof
theorem original_instance : Kernels.original=source Bool.false := rfl
theorem candidate_instance : Kernels.candidate=source Bool.true := rfl
end SourceProof

/-- Exact observed-cell counterexample on the public IO. Both invocations
succeed and their full memory access traces are safe. -/
def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.original,backend:=M,pids:=fun _=>0}] initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=N,pids:=fun _=>0}] initial ∧
    runSchedule [{kernel:=Kernels.original,backend:=M,pids:=fun _=>0}] initial=some left ∧
    runSchedule [{kernel:=Kernels.candidate,backend:=N,pids:=fun _=>0}] initial=some right ∧
    ∃ offset<262144, left.mem "out" offset≠right.mem "out" offset

/-- With all rows selected, zero logits, label zero and BF16 negative-zero adjoints yield
BF16 positive zero in the baseline and negative zero in the candidate at
the first non-target lane. -/
theorem fp_counterexample (rest : Algebra Carrier) :
    counterexampleProblem (model rest) (model rest) (fun _=>True) := by
  obtain ⟨oldSafe,newSafe,left,right,oldRun,newRun,oldCell,newCell⟩ := witness_executions rest
  refine ⟨witnessVals,admitted,trivial,witnessBounds,witnessState,left,right,
    witness_bounded,witness_typed,oldSafe,newSafe,oldRun,newRun,1,by decide,?_⟩
  rw [oldCell,newCell]
  exact distinct_outputs

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _=>True) D R := by
  exact inequivalent rest D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence
private def fp32Operand : FP.Value .fp32 → Carrier := fun v => (FP.cast .bf16 .ieeeValue v, v)

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (model rest) D :=
  ExactFP32Addition.excludes_of_projection R (model rest) D
    fp32Operand Prod.snd (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.FixedModel
