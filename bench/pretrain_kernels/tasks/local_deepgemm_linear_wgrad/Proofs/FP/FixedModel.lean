import bench.pretrain_kernels.tasks.local_deepgemm_linear_wgrad.Contract
import bench.pretrain_kernels.tasks.local_deepgemm_linear_wgrad.Proofs.FP.Graph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_wgrad.FixedModel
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

/-- FP equivalence under the displayed input/rule domains and shared primitive model. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace ScratchProof
/-- The complete original body, including operand layouts and every cast. -/
theorem original_instance : Kernels.original = FP.DeepGemmLinearWeightGradient.source Bool.false := by rfl

/-- The complete candidate body with its original scratch buffers. -/
theorem candidate_instance : Kernels.candidate = FP.DeepGemmLinearWeightGradient.source Bool.true := by rfl

/-- The complete public IO layout, with all typed input/output/scratch cells. -/
theorem public_io (α : Type) : IO.FP.io α = FP.DeepGemmLinearWeightGradient.io α := by rfl
end ScratchProof

/-- Full safe successful typed output equality and exterior memory frame.
`hdot` supplies the source's dot implementation, retaining its precision,
dtypes, options and operand order. No dot arithmetic identity is assumed. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (dotFn : FP.DeepGemmLinearWeightGradient.DotFn α 2048) (hdot : FP.DeepGemmLinearWeightGradient.DotSupported M 2048 dotFn)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.DeepGemmLinearWeightGradient.equivalent M dotFn hdot (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean ScratchProof.original_instance
#axiomsClean ScratchProof.candidate_instance
#axiomsClean ScratchProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_wgrad.FixedModel
