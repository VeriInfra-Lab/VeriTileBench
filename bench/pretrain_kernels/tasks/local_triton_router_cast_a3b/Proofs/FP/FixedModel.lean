import bench.pretrain_kernels.tasks.local_triton_router_cast_a3b.Contract
import bench.pretrain_kernels.tasks.local_triton_router_cast_a3b.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_triton_router_cast_a3b.FixedModel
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

/-- FP equivalence under the displayed input/rule domains and selected primitive models. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace SourceProof
theorem original_instance : Kernels.original = SourceGraph.source Bool.false := by rfl
theorem candidate_instance : Kernels.candidate = SourceGraph.source Bool.true := by rfl
theorem public_io (α : Type) : IO.FP.io α = SourceGraph.io α := by rfl
theorem public_admissible (α : Type) : @IO.FP.admissible α = @SourceGraph.admissible α := by rfl
end SourceProof

/-- Both unchanged source programs have safe successful executions, identical
complete typed outputs and exterior frames under this explicit ordered-dot
software profile. BF16 operands are widened by the same primitive conversion
before each ordered FP32 product and sum. Same-format copies and FP32 loads
preserve their stored values. Arithmetic and nontrivial conversions remain
supplied by M. No numerical rewrite rule, new input restriction or native
backend conformance assertion is added. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem (SourceGraph.model M) (SourceGraph.model M) Allowed D R := by
  exact SourceGraph.equivalent M Allowed D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_triton_router_cast_a3b.FixedModel
