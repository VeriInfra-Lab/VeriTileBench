import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop_wide.Contract
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateWhole
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalWhole
import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop_wide.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScheduleBinding
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_fused_vs_loop_wide.FixedModel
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

/-- Equivalence of the checked-in kernels under the supplied primitive models and rule domain. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.MuonFusedUniform
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.BaddbmmMask (bind_source_trace)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation

set_option maxHeartbeats 22000000

private theorem candidateFits :
    ∀ w ∈ CandidateWhole.requiredPorts, w.2 ≤ WitnessInput.bounds w.1 := by
  have checked : CandidateWhole.requiredPorts.all (fun w => decide (w.2 ≤ WitnessInput.bounds w.1)) = Bool.true := by
    decide +kernel
  intro w inside
  exact of_decide_eq_true (List.all_eq_true.mp checked w inside)

private theorem originalFits :
    ∀ w ∈ OriginalWhole.requiredPorts, w.2 ≤ WitnessInput.bounds w.1 := by
  have checked : OriginalWhole.requiredPorts.all (fun w => decide (w.2 ≤ WitnessInput.bounds w.1)) = Bool.true := by
    decide +kernel
  intro w inside
  exact of_decide_eq_true (List.all_eq_true.mp checked w inside)

/-- The two checked-in programs execute safely on the identical BF16 input
and produce different BF16 values in the first output cell. -/
theorem fp_counterexample (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe WitnessInput.bounds [{kernel := Kernels.original, backend := model rest, pids := fun _ => 0}]
        WitnessInput.sample ∧
      ScheduleSafe WitnessInput.bounds [{kernel := Kernels.candidate, backend := model rest, pids := fun _ => 0}]
        WitnessInput.sample ∧
      runSchedule [{kernel := Kernels.original, backend := model rest, pids := fun _ => 0}]
        WitnessInput.sample = some left ∧
      runSchedule [{kernel := Kernels.candidate, backend := model rest, pids := fun _ => 0}]
        WitnessInput.sample = some right ∧
      left.mem "out" 0 = Cell.mk .bf16 (store16 zero16) ∧
      right.mem "out" 0 = Cell.mk .bf16 (store16 candidateUpdate) := by
  have inputWord (i : Nat) : WitnessInput.sample.mem "input0" i = Cell.mk .bf16 (store16 gradient) := rfl
  have paramWord (i : Nat) : WitnessInput.sample.mem "parameter0" i = Cell.mk .bf16 (store16 zero16) := rfl
  obtain ⟨left, leftTrace, leftWord⟩ :=
    OriginalWhole.run_original rest WitnessInput.bounds Bool.true WitnessInput.sample
      originalFits inputWord (fun i _ => paramWord i)
  obtain ⟨right, rightTrace, rightWord⟩ :=
    CandidateWhole.run_candidate rest WitnessInput.bounds Bool.true WitnessInput.sample
      candidateFits (fun i _ => inputWord i) (fun i _ => paramWord i)
  have l := bind_source_trace Kernels.original (model rest) WitnessInput.bounds WitnessInput.sample left
    (OriginalWhole.code Bool.true) OriginalWhole.wide_source (by rfl) leftTrace
  have c := bind_source_trace Kernels.candidate (model rest) WitnessInput.bounds WitnessInput.sample right
    (CandidateWhole.code Bool.true) CandidateWhole.wide_source (by rfl) rightTrace
  exact ⟨left,right,l.1,c.1,l.2,c.2,leftWord 0 (by decide),rightWord 0 (by decide)⟩

refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _ => True) D R := by
  intro equivalent
  obtain ⟨left,right,_,_,lr,rr,lword,rword⟩ := fp_counterexample rest
  have obs := of_equiv
    (original (model rest) (fun _ => True) D) (candidate (model rest) (fun _ => True) D)
    R equivalent WitnessInput.inputs ⟨WitnessInput.admitted,trivial⟩ WitnessInput.bounds WitnessInput.bounded
    WitnessInput.sample WitnessInput.typed
  simp only [observe,original,candidate,lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0,by decide +kernel⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 107712),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output WitnessInput.inputs first := trivial
  have addr : (IO.FP.io Word).write output WitnessInput.inputs first = 0 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have same := Option.some.inj cell
  rw [lword,rword] at same
  simp only [mapCell,mapValue,id_eq] at same
  have words := congrArg (fun c : Cell Word => (c.read .bf16).bf) same
  have expected : zero16 ≠ candidateUpdate := by
    rw [← update_words.1]
    exact update_words.2.2
  exact expected words

#axiomsClean fp_counterexample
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
end VeriTile.Bench.PretrainKernels.local_muon_fused_vs_loop_wide.FixedModel
