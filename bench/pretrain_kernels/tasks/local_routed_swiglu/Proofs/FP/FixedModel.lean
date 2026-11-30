import bench.bug_detection.ExactFP32Addition
import bench.pretrain_kernels.tasks.local_routed_swiglu.Contract
import bench.pretrain_kernels.tasks.local_routed_swiglu.Proofs.FP.Witness

namespace VeriTile.Bench.PretrainKernels.local_routed_swiglu.FixedModel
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

/-- Unsolved equivalence under the displayed input/rule domains.
Choose primitive models bound to the stated backends before solving this goal. -/
def equivalenceProblem {α : Type} [Inhabited α] (M N : Algebra α)
    (Allowed : (IO.FP.io α).Inputs → Prop) (D : FP.Guarded.Domain α) (R : Rules) : Prop :=
  original M Allowed D ≡[R] candidate N Allowed D

open VeriTile.Triton.FP.RotaryPair (Carrier)
open VeriTile.Triton.FP.RoutedSwiGLU
set_option maxRecDepth 13500
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace SourceProof
theorem original_instance : Kernels.original = source Bool.false := by rfl
theorem candidate_instance : Kernels.candidate = source Bool.true := by rfl
end SourceProof

/-- With gate 1, up projection 9 and route weight 1, the two programs differ
at BF16 output offset zero. The same certified sigmoid word participates in
both full graphs. The earlier BF16 intermediate cast is observable. -/
theorem fp_counterexample (rest : Algebra Carrier) :
    ∃ vals : (IO.FP.io Carrier).Inputs, IO.FP.admissible vals ∧
    ∃ bounds initial left right,
      (IO.FP.io Carrier).InBounds bounds vals ∧
      (IO.FP.io Carrier).InputCells vals initial ∧
      ScheduleSafe bounds [{kernel := Kernels.original,backend := model rest,pids := fun _ => 0}] initial ∧
      ScheduleSafe bounds [{kernel := Kernels.candidate,backend := model rest,pids := fun _ => 0}] initial ∧
      runSchedule [{kernel := Kernels.original,backend := model rest,pids := fun _ => 0}] initial = some left ∧
      runSchedule [{kernel := Kernels.candidate,backend := model rest,pids := fun _ => 0}] initial = some right ∧
      ∃ off < 163840, left.mem "out" off ≠ right.mem "out" off := by
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  refine ⟨witnessVals,trivial,witnessBounds,witnessState,left,right,witness_in_bounds,witness_input_cells,
    witness_safe rest Bool.false,witness_safe rest Bool.true,leftRun,rightRun,0,by decide,?_⟩
  rw [leftCell,rightCell]
  exact output_distinct

refutation fp_inequivalence (rest : Algebra Carrier) (D : FP.Guarded.Domain Carrier) (R : Rules) :
    equivalenceProblem (model rest) (model rest) (fun _ => True) D R := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have leftActual :
      runSchedule [{kernel := Kernels.original,backend := model rest,pids := fun _ => 0}] witnessState =
        some left := leftRun
  have rightActual :
      runSchedule [{kernel := Kernels.candidate,backend := model rest,pids := fun _ => 0}] witnessState =
        some right := rightRun
  have observation := VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.of_equiv
    (original (model rest) (fun _=>True) D) (candidate (model rest) (fun _=>True) D)
    R equivalent witnessVals ⟨trivial,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  simp only [VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation.observe,
    original,candidate,leftActual,rightActual,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (0 : Fin 1)) ((0 : Fin 163840),PUnit.unit)
  simp only [IO.FP.io,IO.core,if_pos trivial] at lane
  change some (mapCell id (left.mem "out" 0))=some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean SourceProof.original_instance
#axiomsClean SourceProof.candidate_instance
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
end VeriTile.Bench.PretrainKernels.local_routed_swiglu.FixedModel
