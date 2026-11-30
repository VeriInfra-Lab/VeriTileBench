import bench.pretrain_kernels.tasks.local_situ_glu_b4x25_saturation_dx.Contract
import bench.pretrain_kernels.tasks.local_situ_glu_b4x25_linear_dx.Proofs.FP.Graph

namespace VeriTile.Bench.PretrainKernels.local_situ_glu_b4x25_saturation_dx.FixedModel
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
/-- The entire original body, retaining every cast, index and operation. -/
theorem original_instance : Kernels.original = FP.SiTUAsymmetricBackward.source Bool.false := by rfl

/-- The entire candidate body with its actual scratch regions. -/
theorem candidate_instance : Kernels.candidate = FP.SiTUAsymmetricBackward.source Bool.true := by rfl

/-- All public input, output and scratch channels are unchanged. -/
theorem public_io (α : Type) : IO.FP.io α = FP.SiTUAsymmetricBackward.io α := by rfl
end ScratchProof

/-- Complete safe successful typed output equivalence and exterior frame.
The shared primitive interpretation retains every original operation, including
casts, broadcasts, conditional selection and concatenation indices. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.SiTUAsymmetricBackward.equivalent M (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean ScratchProof.original_instance
#axiomsClean ScratchProof.candidate_instance
#axiomsClean ScratchProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_situ_glu_b4x25_saturation_dx.FixedModel
