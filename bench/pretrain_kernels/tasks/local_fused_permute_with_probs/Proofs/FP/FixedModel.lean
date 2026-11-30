import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Proofs.FP.Witness
import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Contract

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_with_probs.FixedModel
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

open VeriTile.Triton.FP.FusedWeightedPair
open VeriTile.Triton.FP.PermutePair (Word sample output_words_differ)
open VeriTile.Triton.FP.PermuteProbabilityPair (model)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation
set_option maxHeartbeats 15000000

/-- The identical BF16 inputs produce different BF16 words at output offset 0. -/
def counterexampleProblem (rest : Algebra Word) : Prop :=
  ∃ vals : (IO.FP.io Word).Inputs, IO.FP.admissible vals ∧ ∃ bounds initial left right,
    (IO.FP.io Word).InBounds bounds vals ∧
    (IO.FP.io Word).InputCells vals initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] initial ∧
    runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] initial=some left ∧
    runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] initial=some right ∧
    left.mem "out" 0 ≠ right.mem "out" 0

theorem fp_counterexample (rest : Algebra Word) : counterexampleProblem rest := by
  obtain ⟨left,right,ls,rs,lr,rr,lword,rword⟩ := FPWitness.runs rest
  refine ⟨FPWitness.vals,trivial,FPWitness.bounds,VeriTile.Triton.FP.PermutePair.sample,left,right,
    FPWitness.in_bounds,FPWitness.inputs,ls,rs,lr,rr,?_⟩
  rw [lword,rword]
  exact output_words_differ

refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨left,right,_,_,lr,rr,lword,rword⟩ := FPWitness.runs rest
  have obs := of_equiv
    (original (model rest) (fun _=>True) D)
    (candidate (model rest) (fun _=>True) D)
    R equivalent FPWitness.vals ⟨trivial,trivial⟩ FPWitness.bounds FPWitness.in_bounds
    VeriTile.Triton.FP.PermutePair.sample FPWitness.inputs
  simp only [observe,original,candidate,lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0,by decide +kernel⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 524288),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output FPWitness.vals first := trivial
  have addr : (IO.FP.io Word).write output FPWitness.vals first=0 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have same := Option.some.inj cell
  rw [lword,rword] at same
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
    ¬ FP.Guarded.Models R.assumptions (model rest) D :=
  ExactFP32Addition.excludes_of_projection R (model rest) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_fused_permute_with_probs.FixedModel
