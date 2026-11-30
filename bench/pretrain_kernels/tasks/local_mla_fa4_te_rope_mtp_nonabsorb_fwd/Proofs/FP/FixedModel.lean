import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.Witness
import VeriTile.Meta.Disprove
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.Contract

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.FixedModel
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

/-- Equivalence under the displayed input and rule domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (output_words_differ)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd
open WitnessInput (inputs sample bounds bounded typed)

set_option maxHeartbeats 10000000 in
/-- One admitted input yields a BF16 NaN in the reference and +0 in the candidate
at output coordinate zero. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (FPWitness.arithmetic rest) (FPWitness.arithmetic rest)
      (fun _ => True) D R := by
  intro equal
  obtain ⟨left, right, _, _, lr, rr, leftWord, rightWord⟩ := FPWitness.run_witness rest Bool.true
  have obs := of_equiv
    (original (FPWitness.arithmetic rest) (fun _ => True) D)
    (candidate (FPWitness.arithmetic rest) (fun _ => True) D)
    R equal inputs ⟨WitnessInput.admitted, trivial⟩ bounds bounded sample typed
  simp only [observe, original, candidate, FPWitness.oldJob, FPWitness.newJob,
    FPWitness.oldKernel, FPWitness.newKernel, Bool.false_eq_true, ↓reduceIte] at lr rr obs
  simp only [lr, rr, Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0, by decide⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 65536), PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output inputs first := trivial
  have addr : (IO.FP.io Word).write output inputs first = 0 := by
    change TileShape.linearIndex [65536] ((0 : Fin 65536), PUnit.unit) = 0
    rfl
  have buf : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active, addr, buf] at cell
  have same := Option.some.inj cell
  rw [leftWord, rightWord] at same
  simp only [mapCell, mapValue, id_eq] at same
  exact output_words_differ same

#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Word := FP.PermutePair.store32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (FPWitness.arithmetic rest) D :=
  ExactFP32Addition.excludes_of_projection R (FPWitness.arithmetic rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.FixedModel
