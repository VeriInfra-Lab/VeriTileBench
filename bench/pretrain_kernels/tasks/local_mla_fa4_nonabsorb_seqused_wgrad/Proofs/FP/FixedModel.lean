import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.Proofs.FP.ExecutionFailure
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.Proofs.FP.TypedInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_wgrad.Contract
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.FixedModel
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

/-- Equivalence under the displayed input and primitive domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D


open VeriTile.Triton.FP.PermutePair (Word)
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

/-- The BF16 sequence scatter replaces its scalar accumulator with a tile on
the first iteration. Both checked-in launches therefore fail. -/
theorem both_checked_in_launches_fail (M : Algebra Word) :
    runSchedule [{kernel := Kernels.original, backend := M, pids := fun _=>0}] SequsedWitness.sample=none ∧
    runSchedule [{kernel := Kernels.candidate, backend := M, pids := fun _=>0}] SequsedWitness.sample=none := by
  constructor <;> simp only [runSchedule_singleton,Invocation.run,FP.Structural.exec]
  · exact SequsedFailure.original_fails M _
  · exact SequsedFailure.candidate_fails M _

/-- Distinct invocation contexts require execution witnesses at both ends of
the guarded derivation. This refutation concerns the two failed launches. -/
refutation fp_inequivalence (M : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem M M (fun _=>True) D R := by
  intro related
  let old := original M (fun _=>True) D
  let new := candidate M (fun _=>True) D
  have alternatives := VeriTile.Triton.FP.Structural.ProgramIO.GuardedProgram.equal_context_or_successful_launches
    old new R related SequsedWitness.vals ⟨trivial,trivial⟩
    SequsedWitness.bounds SequsedWitness.in_bounds SequsedWitness.sample SequsedWitness.inputs
  rcases alternatives with same | ⟨x,_,ran,_⟩
  · have equalLengths := congrArg (fun p=>p.jobs.map (fun job=>job.kernel.surfaceBody.length)) same
    exact SequsedFailure.code_lengths_distinct (List.cons.inj equalLengths).1
  · have closed : runSchedule [{kernel := Kernels.original, backend := M, pids := fun _=>0}]
        SequsedWitness.sample=some x := ran
    rw [(both_checked_in_launches_fail M).1] at closed
    contradiction

#axiomsClean both_checked_in_launches_fail
#axiomsClean fp_inequivalence
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_wgrad.FixedModel
