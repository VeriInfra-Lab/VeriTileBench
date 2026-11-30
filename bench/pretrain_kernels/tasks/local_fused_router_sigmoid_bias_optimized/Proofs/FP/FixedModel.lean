import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_optimized.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_optimized.Contract
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.FixedModel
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

/-- Equivalence under the displayed input and primitive domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.FusedRoute.Exact (Value32 selected)
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

/-- Both checked-in launches fail after their first bias-scatter iteration
replaces the scalar accumulator with a vector. -/
theorem both_checked_in_launches_fail (rest : Algebra Value32) :
    runSchedule [{kernel := Kernels.original, backend := selected rest, pids := fun _=>0}] FailureWitness.initial=none ∧
    runSchedule [{kernel := Kernels.candidate, backend := selected rest, pids := fun _=>0}] FailureWitness.initial=none :=
  ⟨FailureWitness.original_fails rest,FailureWitness.candidate_fails rest⟩

/-- The published guarded relation cannot change these distinct source
contexts without a successful launch witness. Both failures are structural;
this conclusion makes no comparison of numerical output values. -/
refutation fp_inequivalence (rest : Algebra Value32) (D : FP.Guarded.Domain Value32) (R : Rules) :
    equivalenceProblem (selected rest) (selected rest) (fun _=>True) D R := by
  intro related
  let old := original (selected rest) (fun _=>True) D
  let new := candidate (selected rest) (fun _=>True) D
  have alternatives := VeriTile.Triton.FP.Structural.ProgramIO.GuardedProgram.equal_context_or_successful_launches old new R related FailureWitness.vals
    ⟨trivial,trivial⟩ FailureWitness.bounds FailureWitness.bounded FailureWitness.initial FailureWitness.input_cells
  rcases alternatives with same | ⟨x,_,ran,_⟩
  · have equalLengths := congrArg (fun p=>p.jobs.map (fun job=>job.kernel.surfaceBody.length)) same
    exact FailureWitness.code_lengths_distinct (List.cons.inj equalLengths).1
  · have closed : runSchedule [{kernel := Kernels.original, backend := selected rest, pids := fun _=>0}]
        FailureWitness.initial=some x := ran
    rw [(both_checked_in_launches_fail rest).1] at closed
    contradiction

#axiomsClean both_checked_in_launches_fail
#axiomsClean fp_inequivalence
end
end VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.FixedModel
