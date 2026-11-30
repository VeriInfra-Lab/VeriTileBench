import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Contract
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.FixedModel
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

open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.LocalCrossEntropyIgnore
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace SourceProof
theorem original_instance : Kernels.original=source Bool.false := rfl
theorem candidate_instance : Kernels.candidate=source Bool.true := rfl
end SourceProof

/-- The original predicate and candidate sentinel check select the same
rows under the canonical label bounds. Both gather the label of a selected
row, gather lane zero for any ignored row, and preserve the same FP32 loss
and zero-output mask. -/
specification fp_equivalence (rest : Algebra Carrier) (Allowed : (IO.FP.io Carrier).Inputs → Prop)
    (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (model rest) (model rest) Allowed D R := by
  exact equivalent rest Allowed D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence
end
end VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.FixedModel
