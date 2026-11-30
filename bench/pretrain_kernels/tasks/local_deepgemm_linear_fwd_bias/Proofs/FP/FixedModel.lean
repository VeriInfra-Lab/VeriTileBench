import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.Contract
import bench.pretrain_kernels.tasks.local_deepgemm_linear_fwd_bias.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.FixedModel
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
theorem original_instance : Kernels.original=SourceGraph.source Bool.false := by rfl
theorem candidate_instance : Kernels.candidate=SourceGraph.source Bool.true := by rfl
theorem public_io : IO.FP.io SourceGraph.Carrier=SourceGraph.io := by rfl
theorem public_admissible : @IO.FP.admissible SourceGraph.Carrier=SourceGraph.admissible := by rfl
end SourceProof

/-- Complete safe successful equivalence of the unchanged BF16 matrix-add
programs in the displayed strict BF16/FP32 word profile. All parameter scales,
source casts, both two-block address expressions, the same ordered dot, BF16/FP32 scratch types and all 524288 outputs
are retained. The separate bias widening is the same FP32 value; multiplication
of that widened BF16 value by exact positive one preserves all words, including
NaNs and signed zeros. Complete runs, access bounds and exterior frames are
proved without additional input restrictions or numerical rewrite admissions.
No native backend conformance is asserted. -/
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
end VeriTile.Bench.PretrainKernels.local_deepgemm_linear_fwd_bias.FixedModel
