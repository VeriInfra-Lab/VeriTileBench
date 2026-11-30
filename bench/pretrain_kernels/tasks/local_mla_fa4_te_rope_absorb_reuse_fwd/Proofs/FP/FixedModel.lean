import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.FixedModel
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_fwd.Contract

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_fwd.FixedModel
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

open VeriTile.Triton.FP.PermutePair (Word)

private theorem same_problem (M N : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem M N (fun _ => True) D R ↔
      VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FixedModel.equivalenceProblem M N
        (fun _ => True) D R := Iff.rfl

/-- The reuse pair has the same typed programs and observations as the rotary absorb pair. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FPWitness.arithmetic rest)
      (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FPWitness.arithmetic rest) (fun _ => True) D R := by
  intro equivalent
  exact VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FixedModel.fp_inequivalence rest D R
    ((same_problem _ _ D R).mp equivalent)

#axiomsClean same_problem
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Word := FP.PermutePair.store32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FPWitness.arithmetic rest) D :=
  ExactFP32Addition.excludes_of_projection R (VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.FPWitness.arithmetic rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_fwd.FixedModel
