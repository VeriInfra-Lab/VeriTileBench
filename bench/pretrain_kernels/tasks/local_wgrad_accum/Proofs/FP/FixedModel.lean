import bench.pretrain_kernels.tasks.local_wgrad_accum.Contract
import bench.pretrain_kernels.tasks.local_wgrad_accum.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_wgrad_accum.FixedModel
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
theorem original_instance : Kernels.original=SourceGraph.source Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=SourceGraph.source Bool.true := by rfl
theorem public_io : IO.FP.io SourceGraph.Carrier=SourceGraph.io := by rfl
theorem public_admissible : @IO.FP.admissible SourceGraph.Carrier=SourceGraph.admissible := by rfl
end SourceProof

/-- Complete safe successful FP equivalence in the displayed ordered-dot software
profile with genuine strict FP32 arithmetic and exact source literals. Each
parameter product is already in canonical word form, so the candidate's extra
multiplication by one preserves it. All-word addition commutativity connects
the two operand orders, including NaNs and signed zeros. No input restriction
or numerical admission is added; native backend conformance is outside scope. -/
specification fp_equivalence (rest : Algebra SourceGraph.Carrier)
    (Allowed : (IO.FP.io SourceGraph.Carrier).Inputs → Prop)
    (D : FP.Guarded.Domain SourceGraph.Carrier) (R : Rules) :
    equivalenceProblem (SourceGraph.model rest) (SourceGraph.model rest) Allowed D R := by
  exact SourceGraph.equivalent rest Allowed D R

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
#axiomsClean SourceProof.public_io
#axiomsClean SourceProof.public_admissible
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_wgrad_accum.FixedModel
