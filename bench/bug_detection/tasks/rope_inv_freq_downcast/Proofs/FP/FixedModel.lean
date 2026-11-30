import bench.bug_detection.ExactFP32Addition
import bench.bug_detection.tasks.rope_inv_freq_downcast.Contract
import bench.bug_detection.tasks.rope_inv_freq_downcast.Proofs.FP.Instance

namespace VeriTile.Bench.BugDetection.rope_inv_freq_downcast.FixedModel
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

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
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
    ∃ offset < 16*64*128, left.mem "out" offset ≠ right.mem "out" offset

open VeriTile.Triton.FP.RotaryPair (Carrier sample toBF)
open VeriTile.Triton.FP.RotaryAngle

theorem fp_counterexample (rest : Algebra Carrier) :
    counterexampleProblem (model rest) (model rest) (fun _=>True) := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := SourceProof.runs rest
  refine ⟨SourceProof.vals,trivial,trivial,SourceProof.bounds,sample (singleNonzero 1376),left,right,
    SourceProof.in_bounds,SourceProof.input_cells,?_,?_,leftRun,rightRun,1312,by decide,?_⟩
  · rw [SourceProof.original_instance]
    exact SourceProof.source_safe rest .reference
  · rw [SourceProof.candidate_instance]
    exact SourceProof.source_safe rest .narrowFrequency
  · rw [leftCell,rightCell]
    exact SourceProof.distinct

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _=>True) D R := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := SourceProof.runs rest
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (original (model rest) (fun _=>True) D) (candidate (model rest) (fun _=>True) D)
    R equivalent SourceProof.vals ⟨trivial,trivial⟩ SourceProof.bounds SourceProof.in_bounds
    (sample (singleNonzero 1376)) SourceProof.input_cells
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    original,candidate,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (0 : Fin 1)) ((1312 : Fin 131072),PUnit.unit)
  simp only [IO.FP.io,IO.core,if_pos trivial] at lane
  change some (mapCell id (left.mem "out" 1312))=some (mapCell id (right.mem "out" 1312)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact SourceProof.distinct cells


#axiomsClean fp_counterexample
#axiomsClean fp_inequivalence

private def fp32Operand : FP.Value .fp32 → Carrier := FP.RotaryPair.Carrier.sf

/-- Exact FP32 rounding on this backend violates admitted ADD-ASSOC on any
domain containing both 2^24 and 1. -/
theorem exact_model_excludes_admission (rest : Algebra Carrier) (R : FP.ScalarArithmetic.Rules)
    (D : FP.Guarded.Domain Carrier)
    (large : D .finite (fp32Operand ExactFP32Addition.big))
    (unit : D .finite (fp32Operand ExactFP32Addition.one)) :
    ¬ FP.Guarded.Models R.assumptions (model rest) D :=
  ExactFP32Addition.excludes_of_projection R (model rest) D
    fp32Operand FP.RotaryPair.toSingle (fun _ => rfl) (fun _ _ => rfl) large unit

#axiomsClean exact_model_excludes_admission

end
end VeriTile.Bench.BugDetection.rope_inv_freq_downcast.FixedModel
