import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Contract
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.OriginalWitnessExecution
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CandidateWitnessExecution
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph
import VeriTile.Meta.Disprove

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.FixedModel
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

/-- Comparison of the checked-in programs under the displayed input and model domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
open CounterexampleInputs (bounds model sample inputs admissible in_bounds input_cells)
open CounterexampleWords (gradient gradient_words)
open WitnessMath (outputLane)

set_option maxHeartbeats 15000000

private theorem launch_run (kernel : ComputeKernel) (M : Algebra Word) (t : State Word)
    (starts : (⟨kernel, M, [], Bool.false, fun _ => 0, fun _ => Bool.true, none⟩ : Invocation Word).initial
      sample = sample) (h : Trace M bounds kernel.surfaceBody sample t) :
    runSchedule [{kernel := kernel, backend := M, pids := fun _ => 0}] sample = some t := by
  simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, starts] using h.ran

/-- Both launches succeed on the same legal input. Their BF16 gradient words
differ at row 4, expert 2 of the output. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _ => True) D R := by
  intro equivalent
  obtain ⟨left, leftTrace, leftWord⟩ := WitnessExecution.original_trace rest
  obtain ⟨right, rightTrace, rightWord⟩ := WitnessExecution.candidate_trace rest
  have leftRun := launch_run Kernels.original (model rest) left rfl leftTrace
  have rightRun := launch_run Kernels.candidate (model rest) right rfl rightTrace
  have observed := of_equiv
    (original (model rest) (fun _ => True) D) (candidate (model rest) (fun _ => True) D)
    R equivalent inputs ⟨admissible, trivial⟩ bounds in_bounds sample input_cells
  simp only [observe, original, candidate, leftRun, rightRun, Option.map_some] at observed
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0, by decide +kernel⟩
  let lane : TileIndex (IO.FP.io Word).outputs[output].shape := (outputLane, PUnit.unit)
  have compared := congrFun (congrFun (Option.some.inj observed) output) lane
  have active : (IO.FP.io Word).outputMask output inputs lane := trivial
  have offset : (IO.FP.io Word).write output inputs lane = outputLane.val := by decide +kernel
  have region : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active, offset, region] at compared
  have equality := Option.some.inj compared
  rw [leftWord, rightWord] at equality
  simp only [mapCell, mapValue, id_eq] at equality
  have value := congrArg (fun cell : Cell Word => (cell.read .bf16).bf) equality
  have distinct : FP.Value.ofBits .bf16 0x0000 ≠ FP.Value.ofBits .bf16 0x3111 := by decide +kernel
  exact distinct (by simpa only [Cell.read_same, store16, gradient_words.1, gradient_words.2] using value)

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
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.FixedModel
