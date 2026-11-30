import bench.pretrain_kernels.tasks.local_adamw_multi_foreach_vs_loop.Contract
import bench.pretrain_kernels.tasks.local_adamw_multi_foreach_vs_loop.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.FixedModel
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

/-- Complete FP equivalence of the two actual 290-phase ADAMW graphs. The
candidate reschedules independent blocks; every paired phase applies the same
ordered arithmetic, casts, literal and sqrt operations to the same input cells.
The supplied primitive model M is shared unchanged. All 16384 output cells,
canonical IO bounds, complete safe successful runs and exterior frames are
proved without additional input restrictions or numerical rewrite assumptions.
This software-model result asserts no native backend conformance. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact SourceGraph.equivalent M Allowed D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.FixedModel
