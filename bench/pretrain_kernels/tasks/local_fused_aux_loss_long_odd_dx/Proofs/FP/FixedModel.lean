import bench.pretrain_kernels.tasks.local_fused_aux_loss_long_odd_dx.Contract

import bench.support.FP.AuxLossBackward

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss_long_odd_dx.FixedModel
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

namespace FusionProof
/-- The exact decimal literal in both unchanged Lean source programs. -/
def coefficient : ℝ := 0.000000012709451007916062

theorem normalized : FP.AuxLossBackward.Normalized 4097 128 524416 := by
  intro i
  have hi := i.isLt
  omega

theorem original_instance : Kernels.original =
    FP.AuxLossBackward.originalSource "input0" "input1" "vmul_2" "vmul_3" "out" 128 524416 coefficient := by rfl

theorem candidate_instance : Kernels.candidate =
    FP.AuxLossBackward.candidateSource "input0" "input1" "candidate_vaux_backward" "out" 4097 128 524416 coefficient := by rfl

theorem public_io (α : Type) : IO.FP.io α =
    FP.AuxLossBackward.io α 4097 128 524416 "input0" "input1" "vmul_2" "vmul_3" "candidate_vaux_backward" "out" := by rfl
end FusionProof

/-- Under bit-preserving FP32 storage, both actual programs perform the same
ordered multiplications. All outputs, safe execution and exterior frames are
proved. Every arithmetic primitive is shared; no numerical rule is assumed. -/
specification fp_equivalence {α : Type} [Inhabited α] (rest : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) :
    equivalenceProblem (FP.Software.fp32Storage rest) (FP.Software.fp32Storage rest) Allowed D R := by
  exact FP.AuxLossBackward.equivalent rest 4097 128 524416 FusionProof.coefficient
    (by decide) FusionProof.normalized "input0" "input1" "vmul_2" "vmul_3" "candidate_vaux_backward" "out"
    (by decide) (fun vals => IO.FP.admissible vals ∧ Allowed vals) D R

#axiomsClean FusionProof.normalized
#axiomsClean FusionProof.original_instance
#axiomsClean FusionProof.candidate_instance
#axiomsClean FusionProof.public_io
#axiomsClean fp_equivalence
#print_fp_assumptions fp_equivalence

end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss_long_odd_dx.FixedModel
