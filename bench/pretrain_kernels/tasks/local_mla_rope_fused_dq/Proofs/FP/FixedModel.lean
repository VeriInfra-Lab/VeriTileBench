import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryWitness
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Contract
namespace VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.FixedModel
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
    ∃ offset < (73728 : Nat), left.mem "out" offset ≠ right.mem "out" offset

open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16 output_words_differ)
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.MLARotary.Prefix (selected)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)

/-- Both checked-in launches complete safely. The original copies the BF16
negative-zero query lane. The candidate recreates the nonrotating slice by
adding BF16 positive-zero padding, so its first output is positive zero. -/
theorem fp_counterexample (rest : Algebra Word) :
    counterexampleProblem (model (selected rest)) (model (selected rest)) (fun _=>True) := by
  obtain ⟨l,r,ls,rs,lr,rr,lword,rword⟩ := FPWitness.run_witness rest
  refine ⟨FPWitness.vals,trivial,trivial,FPWitness.bounds,FPWitness.sample,l,r,
    FPWitness.bounded,FPWitness.typed,ls,rs,lr,rr,0,by decide,?_⟩
  rw [lword,rword]
  exact output_words_differ

refutation fp_inequivalence (rest : Algebra Word) (D : FP.Guarded.Domain Word) (R : Rules) :
    equivalenceProblem (model (selected rest)) (model (selected rest)) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨l,r,_,_,lr,rr,lword,rword⟩ := FPWitness.run_witness rest
  have obs := of_equiv
    (original (model (selected rest)) (fun _=>True) D)
    (candidate (model (selected rest)) (fun _=>True) D)
    R equivalent FPWitness.vals ⟨trivial,trivial⟩ FPWitness.bounds FPWitness.bounded
    FPWitness.sample FPWitness.typed
  simp only [observe,original,candidate,FPWitness.oldJob,FPWitness.newJob] at lr rr obs
  simp only [lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Word).outputs.length := ⟨0,by decide⟩
  let first : TileIndex (IO.FP.io Word).outputs[output].shape := ((0 : Fin 73728),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Word).outputMask output FPWitness.vals first := trivial
  have addr : (IO.FP.io Word).write output FPWitness.vals first=0 := by decide +kernel
  have buf : (IO.FP.io Word).outputs[output].buf="out" := rfl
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
    ¬ FP.Guarded.Models R.assumptions (model (selected rest)) D :=
  ExactFP32Addition.excludes_of_projection R (model (selected rest)) D
    fp32Operand FP.PermutePair.Word.f32 (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.FixedModel
