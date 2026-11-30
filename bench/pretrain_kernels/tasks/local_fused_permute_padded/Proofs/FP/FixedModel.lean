import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.PermuteTrace
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Contract

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_padded.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open FP.Structural
open scoped VeriTile.Spec

abbrev Rules := Spec.Assumptions FP.GuardedFragment

/-- Primitive numerical models are explicit. No whole-program callback runs. -/
def original {α : Type} (decode : α → ℝ) (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ IO.FP.metadataAdmissible decode vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

def candidate {α : Type} (decode : α → ℝ) (M : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (IO.FP.io α) (fun vals => IO.FP.admissible vals ∧ IO.FP.metadataAdmissible decode vals ∧ Allowed vals) D where
  jobs := [{ kernel := Kernels.candidate, backend := M, pids := fun _ => 0 }]
  outputPrecision := [.bf16]

/-- Equivalence of the two declared programs on their original domain. -/
def equivalenceProblem {α : Type} [Inhabited α] (decode : α → ℝ) (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original decode M Allowed D ≡[R] candidate decode N Allowed D


open VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile.Triton.FP.FusedPermutePair (model)
open VeriTile.Triton.FP.PermutePair (Word sample output_words_differ)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation
set_option maxHeartbeats 15000000

/-- An admissible 1856-slot route sends the same signed-zero activation through both kernels. Their BF16 outputs at offset zero differ. -/
def counterexampleProblem (rest : Algebra Word) : Prop :=
  ∃ vals : (IO.FP.io Word).Inputs, IO.FP.admissible vals ∧ IO.FP.metadataAdmissible FP.PaddedRoutes.decode vals ∧ ∃ bounds initial left right,
    (IO.FP.io Word).InBounds bounds vals ∧
    (IO.FP.io Word).InputCells vals initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] initial ∧
    runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] initial=some left ∧
    runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] initial=some right ∧
    left.mem "out" 0 ≠ right.mem "out" 0

theorem fp_counterexample (rest : Algebra Word) : counterexampleProblem rest := by
  obtain ⟨left,right,ls,rs,lr,rr,lword,rword⟩ := AdmittedInput.runs rest
  refine ⟨AdmittedInput.vals,trivial,AdmittedInput.metadata,FPWitness.bounds,AdmittedInput.state,left,right,
    AdmittedInput.in_bounds,AdmittedInput.inputs,ls,rs,lr,rr,?_⟩
  rw [lword,rword]
  exact output_words_differ

refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem FP.PaddedRoutes.decode (model rest) (model rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨left,right,_,_,lr,rr,lword,rword⟩ := AdmittedInput.runs rest
  have obs := of_equiv
    (original FP.PaddedRoutes.decode (model rest) (fun _=>True) D)
    (candidate FP.PaddedRoutes.decode (model rest) (fun _=>True) D)
    R equivalent AdmittedInput.vals ⟨trivial,AdmittedInput.metadata,trivial⟩ FPWitness.bounds AdmittedInput.in_bounds
    AdmittedInput.state AdmittedInput.inputs
  simp only [observe,original,candidate,lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0,by decide +kernel⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin (1856 * 2048)),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output AdmittedInput.vals first := trivial
  have addr : (IO.FP.io Word).write output AdmittedInput.vals first=0 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf = "out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have same := Option.some.inj cell
  rw [lword,rword] at same
  simp only [mapCell,mapValue,id_eq] at same
  exact output_words_differ same

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

end
end VeriTile.Bench.PretrainKernels.local_fused_permute_padded.FixedModel
