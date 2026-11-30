import bench.bug_detection.tasks.gemma_one_plus_w_bf16.Proofs.FP.Values
import bench.bug_detection.tasks.rmsnorm_w_fp16_roundtrip.Proofs.FP.Witness
import bench.bug_detection.tasks.gemma_one_plus_w_bf16.IO

namespace VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph (weight32)
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 9000000

def fixedSource (candidate : Bool) := source candidate 16 2048
def io (α : Type) := VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.IO.FP.admissible α
def witnessBounds := VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witnessBounds

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun j => value16 (sampleWord (j.1.val % 2048))
  · exact fun _ => value32 weight32

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals :=
  VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.witness_in_bounds

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j _
  fin_cases i
  · change Cell.mk .bf16 (value16 (sampleWord (TileShape.linearIndex [32768] j % 2048))) =
      Cell.mk .bf16 (value16 (sampleWord (j.1.val % 2048)))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · rfl

def witnessExecution (rest : Algebra Carrier) (candidate : Bool) :
    {t : State Carrier // run (model rest) (fixedSource candidate).surfaceBody witnessState = some t} :=
  execution (model rest) candidate 16 2048 witnessState

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := fixedSource candidate,backend := model rest,pids := fun _ => 0}]
      witnessState := by
  rw [scheduleSafe_singleton]
  exact safe (model rest) candidate 16 2048 witnessBounds
    (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.x_bound])
    (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.w_bound])
    (by simp [witnessBounds,VeriTile.Bench.BugDetection.rmsnorm_w_fp16_roundtrip.SourceGraph.y_bound]) witnessState

theorem witness_output_cell (rest : Algebra Carrier) (candidate : Bool) :
    (witnessExecution rest candidate).val.mem "out" 0 = Cell.mk .bf16 (value16 (expected candidate)) := by
  let r : Fin 16 := ⟨0,by decide⟩
  let j : Fin 2048 := ⟨0,by decide⟩
  have read := output_zero (model rest) candidate 16 2048 witnessState r.isLt j.isLt
  have value := result_first rest candidate 16 r j rfl
  exact read.trans (congrArg (Cell.mk .bf16) value)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel := fixedSource Bool.false,backend := model rest,pids := fun _ => 0}] witnessState=some left ∧
      runSchedule [{kernel := fixedSource Bool.true,backend := model rest,pids := fun _ => 0}] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 (expected Bool.false)) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (expected Bool.true)) := by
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
end VeriTile.Bench.BugDetection.gemma_one_plus_w_bf16.SourceGraph
