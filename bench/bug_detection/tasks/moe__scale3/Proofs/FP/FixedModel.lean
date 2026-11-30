import bench.bug_detection.ExactFP32Addition
import bench.bug_detection.tasks.moe__scale3.Proofs.FP.Schedule
import bench.bug_detection.tasks.moe__scale3.Contract
import VeriTile.Meta.Disprove
namespace VeriTile.Bench.BugDetection.moe__scale3.FixedModel
open VeriTile Triton
noncomputable section
set_option maxRecDepth 10000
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

/-- Equivalence under the displayed input and primitive rule domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

def inequivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  ¬ equivalenceProblem M N Allowed D R

/-- An exact output/interface mismatch is separate from refuting ≡[R]. -/
def counterexampleProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) : Prop :=
  ∃ vals, IO.FP.admissible vals ∧ Allowed vals ∧ ∃ bounds initial left right,
    (IO.FP.io α).InBounds bounds vals ∧
    (IO.FP.io α).InputCells vals initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial ∧
    ScheduleSafe bounds [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial ∧
    runSchedule [{ kernel := Kernels.original, backend := M, pids := fun _ => 0 }] initial = some left ∧
    runSchedule [{ kernel := Kernels.candidate, backend := N, pids := fun _ => 0 }] initial = some right ∧
    ∃ offset < 16*2048, left.mem "out" offset ≠ right.mem "out" offset


open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Triton.FP.MoETopKRenorm (profile)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

/-- With finite BF16 inputs, multiplying by the same FP32 routing weight
before or after the down projection gives distinct observed BF16 words. -/
theorem fp_counterexample (rest : Algebra Carrier) :
    counterexampleProblem (profile rest) (profile rest) (fun _=>True) := by
  obtain ⟨left,ls,lr,lw⟩ := FPWitness.original_runs rest
  obtain ⟨right,rs,rr,rword⟩ := FPWitness.candidate_runs rest
  refine ⟨FPWitness.vals,trivial,trivial,FPWitness.capacityBounds,FP.MoEPacked.witnessInitial,left,right,
    FPWitness.bounded,FPWitness.inputs,ls,rs,lr,rr,0,by decide,?_⟩
  rw [lw,rword]
  exact FPWitness.output_words_differ

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (profile rest) (profile rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨left,_,lr,lw⟩ := FPWitness.original_runs rest
  obtain ⟨right,_,rr,rword⟩ := FPWitness.candidate_runs rest
  have obs := of_equiv
    (original (profile rest) (fun _=>True) D) (candidate (profile rest) (fun _=>True) D)
    R equivalent FPWitness.vals ⟨trivial,trivial⟩ FPWitness.capacityBounds FPWitness.bounded
    FP.MoEPacked.witnessInitial FPWitness.inputs
  simp only [observe,original,candidate,lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Carrier).outputs.length := ⟨0,by decide +kernel⟩
  let first : TileIndex (IO.FP.io Carrier).outputs[output].shape := ((0 : Fin 32768),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Carrier).outputMask output FPWitness.vals first := trivial
  have addr : (IO.FP.io Carrier).write output FPWitness.vals first=0 := by decide +kernel
  have buf : (IO.FP.io Carrier).outputs[output].buf="out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have words := Option.some.inj cell
  rw [lw,rword] at words
  simp only [mapCell,mapValue,id_eq] at words
  exact FPWitness.output_words_differ words

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence
private def fp32Operand : FP.Value .fp32 → Carrier := fun v => (FP.cast .bf16 .ieeeValue v, v)

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (profile rest) D :=
  ExactFP32Addition.excludes_of_projection R (profile rest) D
    fp32Operand Prod.snd (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.BugDetection.moe__scale3.FixedModel
