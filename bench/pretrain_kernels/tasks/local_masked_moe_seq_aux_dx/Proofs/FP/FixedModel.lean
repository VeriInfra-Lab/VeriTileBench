import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Contract
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.WitnessExecution
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.FixedModel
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

/-- Equivalence under the displayed input and primitive model domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MaskedSeqAuxBackward
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation

set_option maxHeartbeats 15000000

/-- For the same admissible BF16 logits and four sequence lengths, two
successful launches write different BF16 gradients in row 24, expert 0. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _ => True) D R := by
  intro equivalent
  obtain ⟨left, right, _, _, ranOld, ranNew, oldCell, newCell⟩ := Tail.witness_runs rest
  have observed := of_equiv
    (original (model rest) (fun _ => True) D) (candidate (model rest) (fun _ => True) D) R
    equivalent inputs ⟨permitted, trivial⟩ bounds bounded sample typed
  simp only [observe, original, candidate, ranOld, ranNew, Option.map_some] at observed
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0, by decide +kernel⟩
  let lane : TileIndex (IO.FP.io Word).outputs[output].shape := ((384 : Fin 512), PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj observed) output) lane
  have active : (IO.FP.io Word).outputMask output inputs lane := trivial
  have offset : (IO.FP.io Word).write output inputs lane = 384 := by decide +kernel
  have region : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active, offset, region] at cell
  have same := Option.some.inj cell
  rw [oldCell, newCell] at same
  simp only [mapCell, mapValue, id_eq] at same
  exact Tail.output_words_differ same

#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Word := FP.PermutePair.store32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (model rest) D :=
  ExactFP32Addition.excludes_of_projection R (model rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.FixedModel
