import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Contract
import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mlp_fc2_wgrad.FixedModel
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
open VeriTile.Triton.FP.MLPConcatWgrad
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

specification fp_equivalence (rest : Algebra Carrier) (Allowed : (IO.FP.io Carrier).Inputs → Prop)
    (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (profile rest) (profile rest) Allowed D R :=
  equivalent rest Allowed D R

#axiomsClean fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_mlp_fc2_wgrad.FixedModel
