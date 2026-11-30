import bench.pretrain_kernels.tasks.local_route_expert_bias.Contract
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedIO

namespace VeriTile.Bench.PretrainKernels.local_route_expert_bias.FixedModel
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

open VeriTile.Triton.FP.RouterScratch

/-- Both source programs complete with safe accesses, identical typed routing
outputs and preserved exterior memory under the same FP32 comparisons. -/
specification fp_equivalence {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (Allowed : (IO.FP.io α).Inputs→Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem (model rest eq lt) (model rest eq lt) Allowed D R :=
  SourceProof.equivalent rest eq lt Allowed D R

#axiomsClean fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_route_expert_bias.FixedModel
