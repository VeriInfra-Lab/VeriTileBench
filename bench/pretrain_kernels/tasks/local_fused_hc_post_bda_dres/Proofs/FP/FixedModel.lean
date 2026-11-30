import bench.pretrain_kernels.tasks.local_fused_hc_post_bda_dres.Contract
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_fused_hc_post_bda_dres.FixedModel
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

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D


namespace ScratchProof
/-- The unchanged row-major index calculation in both actual kernels. -/
def layout : FP.DenseRoundtrip.Layout := ⟨33554432,2,8192,4096,2048,4,2048⟩

theorem normalized : FP.DenseRoundtrip.Normalized 67108864 layout := by
  intro i
  dsimp [layout, FP.DenseRoundtrip.Layout.index]
  have hi := i.isLt
  omega

/-- Full source-instance equalities retain every load, cast, index and store. -/
theorem original_instance : Kernels.original =
    FP.DenseRoundtrip.source "input0" "vto_copy_5" "vto_copy_6" "out" 67108864 layout := by rfl

theorem candidate_instance : Kernels.candidate =
    FP.DenseRoundtrip.source "input0" "candidate_vto_copy_5" "candidate_vto_copy_6" "out" 67108864 layout := by rfl

theorem public_io (α : Type) : IO.FP.io α =
    FP.DenseRoundtrip.io α 67108864 "input0" "vto_copy_5" "vto_copy_6"
      "candidate_vto_copy_5" "candidate_vto_copy_6" "out" := by rfl
end ScratchProof

/-- Scratch names may differ. Both complete invocations succeed safely,
produce the same BF16 output cells, and preserve their exact exterior frames.
The FP32 load and both casts are kept; no numerical rule is required. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.DenseRoundtrip.equivalent M 67108864 ScratchProof.layout ScratchProof.normalized
    "input0" "vto_copy_5" "vto_copy_6" "candidate_vto_copy_5" "candidate_vto_copy_6" "out"
    (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean ScratchProof.normalized
#axiomsClean ScratchProof.original_instance
#axiomsClean ScratchProof.candidate_instance
#axiomsClean ScratchProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence


end
end VeriTile.Bench.PretrainKernels.local_fused_hc_post_bda_dres.FixedModel
