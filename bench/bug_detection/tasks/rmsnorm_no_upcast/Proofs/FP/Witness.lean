import bench.bug_detection.tasks.rmsnorm_no_upcast.Proofs.FP.Values
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Witness
import bench.bug_detection.tasks.rmsnorm_no_upcast.IO

namespace VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (witnessState)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8500000

def expected (candidate : Bool) : FP.Value .bf16 :=
  if candidate then output16 else VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.expected Bool.false

def io (α : Type) := VeriTile.Bench.BugDetection.rmsnorm_no_upcast.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.rmsnorm_no_upcast.IO.FP.admissible α

def witnessVals : (io Carrier).Inputs := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witnessVals
def witnessBounds := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witnessBounds

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals :=
  VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witness_in_bounds

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState :=
  VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witness_input_cells

def witnessExecution (rest : Algebra Carrier) (candidate : Bool) : State Carrier :=
  if candidate then (execution (model rest) (bf16_sum_supported rest) 16 2048 witnessState).val
  else (VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witnessExecution (baseRest rest) Bool.false).val

theorem witness_run (rest : Algebra Carrier) (candidate : Bool) :
    run (model rest) (source candidate).surfaceBody witnessState = some (witnessExecution rest candidate) := by
  cases candidate
  · simpa only [witnessExecution, Bool.false_eq_true, ↓reduceIte, model, source] using
      (VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witnessExecution (baseRest rest) Bool.false).property
  · simpa only [witnessExecution, ↓reduceIte, source] using
      (execution (model rest) (bf16_sum_supported rest) 16 2048 witnessState).property

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate, backend := model rest, pids := fun _ => 0}]
      witnessState := by
  cases candidate
  · exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witness_safe (baseRest rest) Bool.false
  · rw [scheduleSafe_singleton]
    exact safe (model rest) (bf16_sum_supported rest) 16 2048 witnessBounds
      (by simp [witnessBounds, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.x_bound])
      (by simp [witnessBounds, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.w_bound])
      (by simp [witnessBounds, VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.y_bound]) witnessState

theorem witness_output_cell (rest : Algebra Carrier) (candidate : Bool) :
    (witnessExecution rest candidate).mem "out" 0 = Cell.mk .bf16 (value16 (expected candidate)) := by
  cases candidate
  · simp only [witnessExecution, expected, Bool.false_eq_true, ↓reduceIte]
    exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witness_output_cell (baseRest rest) Bool.false
  · simp only [witnessExecution, expected, ↓reduceIte]
    have rows : 0 < (16 : Nat) := by decide
    have width : 0 < (2048 : Nat) := by decide
    have formula := output_zero (model rest) (bf16_sum_supported rest) 16 2048 witnessState rows width
    have payload := result_value rest 16 (⟨0,rows⟩,⟨0,width⟩,PUnit.unit)
    exact formula.trans (congrArg (Cell.mk .bf16) payload)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel := source Bool.false, backend := model rest, pids := fun _ => 0}] witnessState=some left ∧
      runSchedule [{kernel := source Bool.true, backend := model rest, pids := fun _ => 0}] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (expected Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (expected Bool.true)) := by
  refine ⟨witnessExecution rest Bool.false,witnessExecution rest Bool.true,?_,?_,
    witness_output_cell rest Bool.false,witness_output_cell rest Bool.true⟩
  · rw [runSchedule_singleton]
    exact witness_run rest Bool.false
  · rw [runSchedule_singleton]
    exact witness_run rest Bool.true

#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_run
#axiomsClean witness_safe
#axiomsClean witness_output_cell
#axiomsClean witness_outputs
end
end VeriTile.Bench.BugDetection.rmsnorm_no_upcast.SourceGraph
