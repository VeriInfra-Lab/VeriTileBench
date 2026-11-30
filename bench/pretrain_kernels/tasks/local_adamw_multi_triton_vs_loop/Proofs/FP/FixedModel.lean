import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Contract
import bench.pretrain_kernels.tasks.local_adamw_multi_triton_vs_loop.Proofs.FP.Witness

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.FixedModel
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
  outputPrecision := [.fp32]

def candidate {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.fp32]

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open SourceGraph

/-- The actual executions observe opposite signed zero words. -/
theorem fp_counterexample (rest : Algebra Word) :
    ∃ left right, ScheduleSafe bounds [originalInvocation rest] seed ∧
      ScheduleSafe bounds [candidateInvocation rest] seed ∧
      runSchedule [originalInvocation rest] seed=some left ∧
      runSchedule [candidateInvocation rest] seed=some right ∧
      left.mem "out" 0=Cell.mk .real negZero ∧ right.mem "out" 0=Cell.mk .real posZero :=
  counterexample rest

/-- With negative-zero parameters and a positive-zero gradient, the separate
update preserves negative zero. The fused update writes positive zero. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _=>True) D R := by
  exact inequivalent rest D R

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence
private def fp32Operand : FP.Value .fp32 → Word := id

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (model rest) D :=
  ExactFP32Addition.excludes_of_projection R (model rest) D
    fp32Operand id (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_triton_vs_loop.FixedModel
