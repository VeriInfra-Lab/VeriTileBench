import bench.pretrain_kernels.tasks.local_router_gating.Contract
import bench.pretrain_kernels.tasks.local_router_gating.Proofs.FP.Graph

namespace VeriTile.Bench.PretrainKernels.local_router_gating.FixedModel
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

/-- FP equivalence of the fixed Lean programs under the displayed domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

namespace SourceProof
/-- The complete source, with all casts, branches and index expressions. -/
theorem original_instance : Kernels.original = FP.RouterGating.source Bool.false := by rfl

theorem candidate_instance : Kernels.candidate = FP.RouterGating.source Bool.true := by rfl

/-- All public typed windows, including every scratch buffer. -/
theorem public_io (α : Type) : IO.FP.io α = FP.RouterGating.io α := by rfl
end SourceProof

/-- Full safe successful typed equality and exterior frames. Each supplied
dot implements the same source primitive, without any arithmetic dot law. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (dot3 : FP.RouterGating.DotFn3 α 256) (hdot3 : FP.RouterGating.DotSupported3 M 256 dot3)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.RouterGating.equivalent M dot3 hdot3 (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_router_gating.FixedModel
