import bench.pretrain_kernels.tasks.local_expert_bias_update_zero_mean.Contract
import bench.pretrain_kernels.tasks.local_expert_bias_update_zero_mean.Proofs.FP.Graph

namespace VeriTile.Bench.PretrainKernels.local_expert_bias_update_zero_mean.FixedModel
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

/-- FP equivalence under the displayed input/rule domains and shared primitive model. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace ScratchProof
/-- The complete, unchanged original source, including casts and reductions. -/
theorem original_instance : Kernels.original = FP.ExpertBiasUpdateZeroMean.source Bool.false := by rfl

/-- The complete, unchanged candidate source with its actual scratch regions. -/
theorem candidate_instance : Kernels.candidate = FP.ExpertBiasUpdateZeroMean.source Bool.true := by rfl

/-- All input/output/scratch cells and windows use the original public IO. -/
theorem public_io (α : Type) : IO.FP.io α = FP.ExpertBiasUpdateZeroMean.io α := by rfl
end ScratchProof

/-- Full safe successful typed output equality and finite exterior frame.
Reductions retain their original inputs, layout, precision and order. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (lt : α → α → Bool) (hlt : M.compareLt none .real = some lt)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.ExpertBiasUpdateZeroMean.equivalent M lt hlt (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean ScratchProof.original_instance
#axiomsClean ScratchProof.candidate_instance
#axiomsClean ScratchProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_expert_bias_update_zero_mean.FixedModel
