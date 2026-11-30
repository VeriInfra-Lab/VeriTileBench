import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Execution
import VeriTile.Meta.Disprove
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Contract

namespace VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FixedModel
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

/-- Equivalence under the displayed input and primitive domains. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D


open VeriTile.Triton.FP.TEMlaPair (selected)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation
set_option maxHeartbeats 17000000

/-- A finite BF16 input with a zero output gradient gives NaN in the original and
positive zero in the candidate. The original overflows its BF16 score storage. -/
def counterexampleProblem (rest : Algebra Carrier) : Prop :=
  ∃ vals : (IO.FP.io Carrier).Inputs, IO.FP.admissible vals ∧ ∃ bounds initial left right,
    (IO.FP.io Carrier).InBounds bounds vals ∧
    (IO.FP.io Carrier).InputCells vals initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.original,backend:=selected rest,pids:=fun _=>0}] initial ∧
    ScheduleSafe bounds [{kernel:=Kernels.candidate,backend:=selected rest,pids:=fun _=>0}] initial ∧
    runSchedule [{kernel:=Kernels.original,backend:=selected rest,pids:=fun _=>0}] initial=some left ∧
    runSchedule [{kernel:=Kernels.candidate,backend:=selected rest,pids:=fun _=>0}] initial=some right ∧
    left.mem "out" 0 ≠ right.mem "out" 0

theorem fp_counterexample (rest : Algebra Carrier) : counterexampleProblem rest := by
  obtain ⟨left,ls,lr,lword⟩ := FPWitness.original_runs rest
  obtain ⟨right,rs,rr,rword⟩ := FPWitness.candidate_runs rest
  refine ⟨FPWitness.vals,trivial,FPWitness.bounds,FPWitness.initial,left,right,
    FPWitness.bounded,FPWitness.inputs,ls,rs,lr,rr,?_⟩
  rw [lword,rword]
  exact FPWitness.words_differ

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (selected rest) (selected rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨left,_,lr,lword⟩ := FPWitness.original_runs rest
  obtain ⟨right,_,rr,rword⟩ := FPWitness.candidate_runs rest
  have obs := of_equiv
    (original (selected rest) (fun _=>True) D) (candidate (selected rest) (fun _=>True) D)
    R equivalent FPWitness.vals ⟨trivial,trivial⟩ FPWitness.bounds FPWitness.bounded
    FPWitness.initial FPWitness.inputs
  simp only [observe,original,candidate,lr,rr,Option.map_some] at obs
  let output : Fin (IO.FP.io Carrier).outputs.length := ⟨0,by decide +kernel⟩
  let first : TileIndex (IO.FP.io Carrier).outputs[output].shape := ((0 : Fin 131072),PUnit.unit)
  have cell := congrFun (congrFun (Option.some.inj obs) output) first
  have active : (IO.FP.io Carrier).outputMask output FPWitness.vals first := trivial
  have addr : (IO.FP.io Carrier).write output FPWitness.vals first=0 := by decide +kernel
  have buf : (IO.FP.io Carrier).outputs[output].buf = "out" := rfl
  simp only [if_pos active,addr,buf] at cell
  have same := Option.some.inj cell
  rw [lword,rword] at same
  simp only [mapCell,mapValue,id_eq] at same
  exact FPWitness.words_differ same

#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Carrier := fun v => (FP.cast .bf16 .ieeeValue v, v)

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (selected rest) D :=
  ExactFP32Addition.excludes_of_projection R (selected rest) D
    fp32Operand Prod.snd (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dv.FixedModel
