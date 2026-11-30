import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Proofs.FP.Witness
import bench.pretrain_kernels.tasks.local_fused_permute_dprobs.Contract

namespace VeriTile.Bench.PretrainKernels.local_fused_permute_dprobs.FixedModel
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

open VeriTile.Triton.FP.PermutePair (Word sample)
open VeriTile.Triton.FP.PermuteProbabilityPair (model)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (observe of_equiv)

/-- The original reads a scalar register on the second scatter iteration after
    its first iteration has overwritten the register with a tile. The
    candidate completes its actual launch on the same typed input. -/
theorem fp_counterexample (rest : Algebra Word) :
    runSchedule [{kernel:=Kernels.original,backend:=model rest,pids:=fun _=>0}] sample=none ∧
    ∃ final, ScheduleSafe FPWitness.bounds [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] sample ∧
      runSchedule [{kernel:=Kernels.candidate,backend:=model rest,pids:=fun _=>0}] sample=some final :=
  ⟨FPWitness.reference_fails (model rest),FPWitness.candidate_runs rest⟩

refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨failed,final,_,successful⟩ := fp_counterexample rest
  have observation := of_equiv
    (original (model rest) (fun _=>True) D)
    (candidate (model rest) (fun _=>True) D)
    R equivalent FPWitness.vals ⟨trivial,trivial⟩ FPWitness.bounds FPWitness.in_bounds
    sample FPWitness.inputs
  simp only [observe,original,candidate,failed,successful,Option.map_none,Option.map_some] at observation
  cases observation

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence
end
end VeriTile.Bench.PretrainKernels.local_fused_permute_dprobs.FixedModel
