import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Proofs.FP.Failure
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Proofs.FP.DeclaredPorts
import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_simple.Proofs.FP.DerivationExecution
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.Contract

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.FixedModel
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

/-- Equivalence of the checked-in kernels under the supplied primitive models and rule domain. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D



open VeriTile.Triton.FP.PermutePair (Word)

set_option maxRecDepth 25000
set_option maxHeartbeats 30000000

private theorem contexts_differ :
    Kernels.original.surfaceBody.length ≠ Kernels.candidate.surfaceBody.length := by
  decide +kernel

/-- The second scatter iteration requests a scalar after the first
iteration has assigned the same register a BF16 tile. -/
theorem candidate_launch_fails (M : Algebra Word) :
    runSchedule [{kernel := Kernels.candidate, backend := M, pids := fun _ => 0}]
      FPWitness.sample = none := by
  simp only [runSchedule_singleton, Invocation.run, FP.Structural.exec]
  exact VeriTile.Triton.FP.FA4Shape.ReuseWeight.candidate_fails M _

refutation fp_inequivalence (M : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem M M (fun _ => True) D R := by
  intro related
  let old := original M (fun _ => True) D
  let new := candidate M (fun _ => True) D
  let io := IO.FP.io Word
  have inBounds := ProgramIO.linear_io_bound io FPWitness.vals (FPWitness.declared_ports Word)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have alternatives :=
    ProgramIO.GuardedProgram.equal_context_or_successful_launches old new R related
      FPWitness.vals ⟨FPWitness.admissible, trivial⟩ _ inBounds FPWitness.sample FPWitness.inputs
  rcases alternatives with same | ⟨_, final, _, ran⟩
  · have lengths := congrArg (fun p => p.jobs.map (fun j => j.kernel.surfaceBody.length)) same
    exact contexts_differ (List.cons.inj lengths).1
  · change runSchedule [{kernel := Kernels.candidate, backend := M, pids := fun _ => 0}]
      FPWitness.sample = some final at ran
    rw [candidate_launch_fails M] at ran
    contradiction

#axiomsClean candidate_launch_fails
#axiomsClean fp_inequivalence

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_reuse_wgrad.FixedModel
