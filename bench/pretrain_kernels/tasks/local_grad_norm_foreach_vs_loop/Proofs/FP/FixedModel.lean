import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Contract
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.FixedModel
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
  outputPrecision := [.real]

def candidate {α : Type} (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.real]

/-- Equivalence of the fixed source pair under the displayed input/rule domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace SourceProof
theorem original_instance : Kernels.original=SourceGraph.source Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=SourceGraph.source Bool.true := by rfl
theorem public_io {α : Type} : IO.FP.io α=SourceGraph.io α := by rfl
theorem public_admissible {α : Type} : @IO.FP.admissible α=@SourceGraph.admissible α := by rfl
end SourceProof

/-- Complete safe successful equivalence for all input cells. Both source graphs
retain the same 32 ordered FP32 squared-norm reductions and sqrt operations;
the candidate schedules independent copies and reductions in a different order.
The explicit shared primitive profile uses identity same-format real-channel
storage casts, including the extra source FP64 copy. All arithmetic, reductions,
FP32 loads and casts across formats still come from M. Every source precision,
index, cast, all 32 outputs and all exterior frames are retained. No additional
input restriction or numerical admission is added; no native conformance is asserted. -/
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
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.FixedModel
