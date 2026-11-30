import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Contract
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.FixedModel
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


open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
open WitnessInput (inputs sample bounds bounded typed)

private theorem outputs_differ : bf (FP.Value.qNaN .bf16) ≠ bf plus16 := by
  intro same
  have bits := congrArg (fun c : Cell Word => (c.read .bf16).bf) same
  exact (show FP.Value.qNaN .bf16 ≠ plus16 by decide +kernel) bits

set_option maxHeartbeats 10000000 in
/-- At the admitted witness input, the reference writes BF16 NaN and the candidate
writes BF16 positive zero at output index zero. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (FPWitness.sharedBackend rest) (FPWitness.sharedBackend rest) (fun _ => True) D R := by
  intro equal
  obtain ⟨left, right, _, _, lr, rr, leftWord, rightWord⟩ := FPWitness.run_witness rest
  have observed := of_equiv
    (original (FPWitness.sharedBackend rest) (fun _ => True) D)
    (candidate (FPWitness.sharedBackend rest) (fun _ => True) D)
    R equal inputs ⟨WitnessInput.admitted, trivial⟩ bounds bounded sample typed
  simp only [observe, original, candidate, FPWitness.oldJob, FPWitness.newJob] at lr rr observed
  simp only [lr, rr, Option.map_some] at observed
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0, by decide⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 917504), PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj observed) output) first
  have active : (IO.FP.io Word).outputMask output inputs first := trivial
  have address : (IO.FP.io Word).write output inputs first = 0 := rfl
  have buffer : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active, address, buffer] at cell
  have same := Option.some.inj cell
  rw [leftWord, rightWord] at same
  simp only [mapCell, mapValue, id_eq] at same
  exact outputs_differ same

#axiomsClean fp_inequivalence


private def fp32Operand : FP.Value .fp32 → Word := FP.PermutePair.store32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (FPWitness.sharedBackend rest) D :=
  ExactFP32Addition.excludes_of_projection R (FPWitness.sharedBackend rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.FixedModel
