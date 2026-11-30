import bench.bug_detection.tasks.ben_chunked_reduction.Proofs.FP.Output
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_chunked_reduction.IO

namespace VeriTile.Triton.FP.ChunkedReduction
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 9000000

def fixedSource (candidate : Bool) := source candidate 16
def io (α : Type) := VeriTile.Bench.BugDetection.ben_chunked_reduction.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.ben_chunked_reduction.IO.FP.admissible α
def witnessBounds := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witnessBounds

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun j => value16 (sample (j.1.val % 2048))
  · exact fun _ => value32 weightWord

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals :=
  VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witness_in_bounds

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j _
  fin_cases i
  · change Cell.mk .bf16 (value16 (sample (TileShape.linearIndex [32768] j % 2048))) =
      Cell.mk .bf16 (value16 (sample (j.1.val % 2048)))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · rfl

def witnessExecution (rest : Algebra Carrier) (candidate : Bool) :
    {t : State Carrier // run (model rest) (fixedSource candidate).surfaceBody witnessState = some t} :=
  execution rest candidate 16

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := fixedSource candidate,backend := model rest,pids := fun _ => 0}]
      witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.safe (model rest) Bool.false 16 2048 2048.0 witnessBounds
      (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.x_bound])
      (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.w_bound])
      (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.y_bound]) witnessState
  · exact candidate_safe (model rest) 16 witnessBounds
      (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.x_bound])
      (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.w_bound])
      (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.y_bound]) witnessState

theorem witness_output_cell (rest : Algebra Carrier) (candidate : Bool) :
    (witnessExecution rest candidate).val.mem "out" 0 = Cell.mk .bf16 (value16 (outputWord candidate)) := by
  exact output_cell rest candidate 16 (0 : Fin 16) (0 : Fin 2048) rfl

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel := fixedSource Bool.false,backend := model rest,pids := fun _ => 0}] witnessState=some left ∧
      runSchedule [{kernel := fixedSource Bool.true,backend := model rest,pids := fun _ => 0}] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (outputWord Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (outputWord Bool.true)) := by
  refine ⟨(witnessExecution rest Bool.false).val,(witnessExecution rest Bool.true).val,?_,?_,
    witness_output_cell rest Bool.false,witness_output_cell rest Bool.true⟩
  · rw [runSchedule_singleton]
    exact (witnessExecution rest Bool.false).property
  · rw [runSchedule_singleton]
    exact (witnessExecution rest Bool.true).property

#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witnessExecution
#axiomsClean witness_safe
#axiomsClean witness_output_cell
#axiomsClean witness_outputs
end
end VeriTile.Triton.FP.ChunkedReduction
