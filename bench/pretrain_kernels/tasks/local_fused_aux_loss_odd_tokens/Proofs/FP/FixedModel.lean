import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_fused_aux_loss_odd_tokens.Contract
import bench.pretrain_kernels.tasks.local_fused_aux_loss_odd_tokens.Proofs.FP.Instance

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss_odd_tokens.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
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

/-- Floating-point equivalence of the fixed source pair on its declared input domain. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D


/-- A complete safe execution of each source from a common admissible input,
with different values in the single output cell. -/
def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < (1 : Nat), left.mem "out" offset ≠ right.mem "out" offset


open VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph

/-- In the first column, the FP32 inputs 2^24, 1 and -2^24 produce zero
under the original ordered column sum. With grid two, the candidate
adds the first and third inputs in one block, preserves the scaled 1
in the other, and returns it after its masked FP64 accumulation. -/
theorem fp_counterexample (rest : Algebra Carrier) :
    counterexampleProblem (model rest SourceProof.coefficient) (model rest SourceProof.coefficient)
      (fun _ => True) := by
  obtain ⟨vals, admissibleInput, bounds, initial, left, right, inBounds, inputs, safeL, safeR,
    runL, runR, offset, inOutput, differs⟩ :=
    counterexample_witness rest SourceProof.coefficient SourceProof.scale 510 127 17 (by decide)
  unfold counterexampleProblem
  rw [SourceProof.original_instance, SourceProof.candidate_instance]
  exact ⟨vals, admissibleInput, trivial, bounds, initial, left, right, inBounds, inputs,
    safeL, safeR, runL, runR, offset, inOutput, differs⟩

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (model rest SourceProof.coefficient) (model rest SourceProof.coefficient)
      (fun _ => True) D R := by
  unfold equivalenceProblem original candidate
  rw [SourceProof.original_instance, SourceProof.candidate_instance]
  exact inequivalent rest SourceProof.coefficient SourceProof.scale 510 127 17 (by decide) D R

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Carrier := .word32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (model rest SourceProof.coefficient) D :=
  ExactFP32Addition.excludes_of_embedding R (model rest SourceProof.coefficient) D
    fp32Operand (by intro x y h; cases h; rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss_odd_tokens.FixedModel
