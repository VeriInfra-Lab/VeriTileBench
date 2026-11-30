import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Witness
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Contract

namespace VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FixedModel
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


def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < (65536 : Nat), left.mem "out" offset ≠ right.mem "out" offset

open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.ChunkedLM (model bf)
open VeriTile.Triton.FP.ChunkedLM.WGrad (unit16)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)

theorem output_words_differ : bf plus16 ≠ bf unit16 := by
  intro same
  have bits := congrArg (fun c : Cell Word => (c.read .bf16).bf) same
  exact (show plus16 ≠ unit16 by decide +kernel) bits

/-- The complete schedules execute safely on the same admitted inputs.
At class 1 and feature 0, the strict FP32 products include 2^24, 1,
and -2^24. Sequential accumulation discards the 1. The candidate's
second chunk instead sums 1 and -2^24 before adding the first chunk.
BF16 output storage preserves the resulting positive zero versus one. -/
theorem fp_counterexample (rest : Algebra Word) :
    counterexampleProblem (model rest) (model rest) (fun _=>True) := by
  obtain ⟨l,r,ls,rs,lr,rr,lword,rword⟩ := FPWitness.run_witness rest
  refine ⟨FPWitness.vals,FPWitness.admitted,trivial,FPWitness.bounds,FPWitness.sample,l,r,
    FPWitness.bounded,FPWitness.typed,ls,rs,lr,rr,64,by decide,?_⟩
  rw [lword,rword]
  exact output_words_differ

refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨l,r,_,_,lr,rr,lword,rword⟩ := FPWitness.run_witness rest
  have obs := of_equiv
    (original (model rest) (fun _=>True) D)
    (candidate (model rest) (fun _=>True) D)
    R equivalent FPWitness.vals ⟨FPWitness.admitted,trivial⟩ FPWitness.bounds FPWitness.bounded
    FPWitness.sample FPWitness.typed
  simp only [observe,original,candidate,FPWitness.oldJob,FPWitness.newJob] at lr rr obs
  simp only [lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0,by decide⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((64 : Fin 65536),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output FPWitness.vals first := trivial
  have addr : (IO.FP.io Word).write output FPWitness.vals first=64 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf="out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have same := Option.some.inj cell
  rw [lword,rword] at same
  simp only [mapCell,mapValue,id_eq] at same
  exact output_words_differ same

#axiomsClean output_words_differ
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
end VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.FixedModel
