import bench.pretrain_kernels.tasks.local_fused_probs_scale_dx.Contract

import bench.support.FP.DenseScale

namespace VeriTile.Bench.PretrainKernels.local_fused_probs_scale_dx.FixedModel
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
/-- Integer-address normalization of the unchanged two-dimensional layout. -/
theorem normalized : FP.AuxLossBackward.Normalized 4096 2048 8388608 := by
  intro i
  have hi := i.isLt
  omega

theorem original_instance : Kernels.original =
    FP.DenseScale.source "input1" "input0" "vto_copy_2" "vmul_1" "vto_copy_3" "out" 4096 2048 8388608 := by rfl

theorem candidate_instance : Kernels.candidate =
    FP.DenseScale.source "input1" "input0" "candidate_vto_copy_2" "candidate_vmul_1" "candidate_vto_copy_3" "out" 4096 2048 8388608 := by rfl

theorem public_io (α : Type) : IO.FP.io α =
    FP.DenseScale.io α Bool.true 4096 8388608 "input1" "input0" "vto_copy_2" "vmul_1" "vto_copy_3" "candidate_vto_copy_2" "candidate_vmul_1" "candidate_vto_copy_3" "out" := by rfl
end ScratchProof

/-- All three scratch write/read stages retain their casts and FP32-load
primitive. Safe successful executions agree on every output cell and preserve
their finite exterior frames, for any shared arithmetic model and input set. -/
specification fp_equivalence {α : Type} [Inhabited α] (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem M M Allowed D R := by
  exact FP.DenseScale.equivalent M Bool.true 4096 2048 8388608 (by decide) ScratchProof.normalized
    "input1" "input0" "vto_copy_2" "vmul_1" "vto_copy_3" "candidate_vto_copy_2" "candidate_vmul_1" "candidate_vto_copy_3" "out" (by decide) (by decide)
    (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean ScratchProof.normalized
#axiomsClean ScratchProof.original_instance
#axiomsClean ScratchProof.candidate_instance
#axiomsClean ScratchProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_fused_probs_scale_dx.FixedModel
