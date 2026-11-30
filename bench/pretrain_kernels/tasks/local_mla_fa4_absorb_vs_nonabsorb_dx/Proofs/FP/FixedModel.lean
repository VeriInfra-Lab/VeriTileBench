import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseWitness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Contract

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.FixedModel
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
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
open SparseInput (inputs sample bounds bounded typed)

/-- Two finite BF16 upstream entries produce different input gradients at output coordinate zero.
The reference accumulates finite weighted contributions. The candidate reconstructs unit
weights and overflows before multiplying by a zero value coefficient. Both schedules are safe. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (SparseWitness.backend rest) (SparseWitness.backend rest)
      (fun _ => True) D R := by
  intro equal
  obtain ⟨reference, proposed, _, _, oldRun, newRun, lhs, rhs⟩ := SparseWitness.run_witness rest
  have observed := of_equiv
    (original (SparseWitness.backend rest) (fun _ => True) D)
    (candidate (SparseWitness.backend rest) (fun _ => True) D)
    R equal inputs ⟨SparseInput.admitted, trivial⟩ bounds bounded sample typed
  simp only [observe, original, candidate, SparseWitness.oldJob, SparseWitness.newJob] at oldRun newRun observed
  simp only [oldRun, newRun, Option.map_some] at observed
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0, by decide⟩
  let coord : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 131072), PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj observed) output) coord
  have active : (IO.FP.io Word).outputMask output inputs coord := trivial
  have addr : (IO.FP.io Word).write output inputs coord = 0 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active, addr, buf] at cell
  have same := Option.some.inj cell
  rw [lhs, rhs] at same
  simp only [mapCell, mapValue] at same
  have words := congrArg (fun word : Cell Word => (word.read .bf16).bf) same
  exact (show FP.PermutePair.plus16 ≠ FP.NonAbsorbWideScore.nan16 by decide +kernel) words

#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Word := FP.PermutePair.store32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (SparseWitness.backend rest) D :=
  ExactFP32Addition.excludes_of_projection R (SparseWitness.backend rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.FixedModel
