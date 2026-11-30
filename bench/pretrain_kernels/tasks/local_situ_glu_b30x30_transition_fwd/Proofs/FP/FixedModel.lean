import bench.pretrain_kernels.tasks.local_situ_glu_b30x30_transition_fwd.Contract
import bench.pretrain_kernels.tasks.local_situ_glu_b30x30_linear_fwd.Proofs.FP.Graph

namespace VeriTile.Bench.PretrainKernels.local_situ_glu_b30x30_transition_fwd.FixedModel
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

/-- FP equivalence under the displayed input/rule domains and selected primitive models. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace ScratchProof
/-- The complete original body, including its casts and integer addresses. -/
theorem original_instance : Kernels.original = FP.SiTUForward.source Bool.false 1572864 := by rfl

/-- The complete candidate body; only its scratch regions differ. -/
theorem candidate_instance : Kernels.candidate = FP.SiTUForward.source Bool.true 1572864 := by rfl

/-- Every input, output and scratch channel uses the unchanged public IO. -/
theorem public_io (α : Type) : IO.FP.io α = FP.SiTUForward.io α 1572864 := by rfl
end ScratchProof

/-- Safe successful executions agree on all typed output cells and preserve
all memory outside the declared output and scratch channels. All casts and
arithmetic calls are retained, for any shared primitive model and input set. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.SiTUForward.equivalent M 1572864 (by decide)
    (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean ScratchProof.original_instance
#axiomsClean ScratchProof.candidate_instance
#axiomsClean ScratchProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_situ_glu_b30x30_transition_fwd.FixedModel
