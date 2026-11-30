import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.Witness
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Contract

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.FixedModel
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

/-- FP equivalence under the displayed input and rule domains and primitive models. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (output_words_differ)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput (inputs sample bounds bounded typed)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open VeriTile.Triton.FP.PermutePair (plus16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd

def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < (131072 : Nat), left.mem "out" offset ≠ right.mem "out" offset

/-- The same typed and admitted input safely reaches both output stores.
The reference writes BF16 NaN and the candidate writes BF16 positive zero at offset zero. -/
theorem fp_counterexample (rest : Algebra Word) :
    counterexampleProblem (SinkPreparation.model rest) (SinkPreparation.model rest) (fun _ => True) := by
  obtain ⟨l,r,ls,rs,lr,rr,leftWord,rightWord⟩ := FPWitness.run_witness rest
  refine ⟨inputs, VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.admitted, trivial, bounds, sample, l, r, bounded, typed,
    ls, rs, lr, rr, 0, by decide, ?_⟩
  rw [leftWord,rightWord]
  exact output_words_differ

/-- The first output coordinate refutes equivalence at the checked floating-point model. -/
refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (SinkPreparation.model rest) (SinkPreparation.model rest)
      (fun _ => True) D R := by
  intro equal
  obtain ⟨l,r,_,_,lr,rr,leftWord,rightWord⟩ := FPWitness.run_witness rest
  have obs := of_equiv
    (original (SinkPreparation.model rest) (fun _ => True) D)
    (candidate (SinkPreparation.model rest) (fun _ => True) D)
    R equal inputs ⟨VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.admitted,trivial⟩ bounds bounded sample typed
  simp only [observe,original,candidate,FPWitness.oldJob,FPWitness.newJob] at lr rr obs
  simp only [lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0,by decide⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 131072),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output inputs first := trivial
  have addr : (IO.FP.io Word).write output inputs first=0 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf="out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have same := Option.some.inj cell
  rw [leftWord,rightWord] at same
  simp only [mapCell,mapValue,id_eq] at same
  exact output_words_differ same

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Word := FP.PermutePair.store32

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Word) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Word)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (SinkPreparation.model rest) D :=
  ExactFP32Addition.excludes_of_projection R (SinkPreparation.model rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.FixedModel
