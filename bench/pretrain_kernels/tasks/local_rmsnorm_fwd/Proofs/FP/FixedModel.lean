import bench.pretrain_kernels.tasks.local_rmsnorm_fwd.Contract
import bench.pretrain_kernels.tasks.local_rmsnorm_fwd.Proofs.FP.SourceGraph
import VeriTile.Triton.Float.ScalarOpsLaws

namespace VeriTile.Bench.PretrainKernels.local_rmsnorm_fwd.FixedModel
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

namespace SourceProof
theorem original_instance : Kernels.original = SourceGraph.source Bool.false := by rfl

theorem candidate_instance : Kernels.candidate = SourceGraph.source Bool.true := by rfl

theorem public_io (α : Type) : IO.FP.io α = SourceGraph.io α := by rfl
end SourceProof

/-- Both unchanged full forward bodies have equal typed outputs, safe
successful executions and exterior frames in the displayed software profile.
The shared literal certificate binds both epsilon spellings to their exact
FP32 word. The swapped FP32 factors commute by the existing all-word IEEE
software theorem; the public entry adds no arithmetic premise or input guard.
Other casts, intrinsics and reductions remain explicitly supplied by rest. -/
specification fp_equivalence (rest : Algebra (FP.Value .fp32))
    (Allowed : (IO.FP.io (FP.Value .fp32)).Inputs → Prop)
    (D : FP.Guarded.Domain (FP.Value .fp32)) (R : Rules) :
    equivalenceProblem (SourceGraph.model (FP.Software.scalarFP32 rest))
      (SourceGraph.model (FP.Software.scalarFP32 rest)) Allowed D R := by
  exact SourceGraph.equivalent (FP.Software.scalarFP32 rest)
    (fun a b => FP.ScalarOpsLaws.mul_comm .ieeeValue a b)
    (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_rmsnorm_fwd.FixedModel
