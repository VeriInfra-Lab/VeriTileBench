import bench.bug_detection.tasks.ben_softmax_logdomain.Proofs.FP.Values
import bench.bug_detection.tasks.ben_softmax_logdomain.IO

namespace VeriTile.Triton.FP.LogSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 9000000

def fixedSource (candidate : Bool) := source candidate 16 256
def io (α : Type) := VeriTile.Bench.BugDetection.ben_softmax_logdomain.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.ben_softmax_logdomain.IO.FP.admissible α
def witnessBounds (q : RegionName) := if q ∈ (io Carrier).buffers then 4096 else 0

def witnessVals : (io Carrier).Inputs :=
  Fin.cases (fun j => value16 (sample (j.1.val%256))) (fun i => Fin.elim0 i)

theorem x_bound : witnessBounds "x"=4096 := by
  simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_softmax_logdomain.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_softmax_logdomain.IO.core]

theorem out_bound : witnessBounds "out"=4096 := by
  simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_softmax_logdomain.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_softmax_logdomain.IO.core]

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    simp only [witnessBounds, if_neg outside]
  · intro i j _
    fin_cases i
    change TileIndex [4096] at j
    change TileShape.linearIndex [4096] j < witnessBounds "x"
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,x_bound] using j.1.isLt
  · intro o j _
    fin_cases o
    change TileIndex [4096] at j
    change TileShape.linearIndex [4096] j < witnessBounds "out"
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,out_bound] using j.1.isLt
  · intro k
    fin_cases k

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j _
  fin_cases i
  change Cell.mk .bf16 (value16 (sample (TileShape.linearIndex [4096] j % 256))) =
    Cell.mk .bf16 (value16 (sample (j.1.val % 256)))
  simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

def witnessExecution (rest : Algebra Carrier) (candidate : Bool) :
    {t : State Carrier // run (model rest) (fixedSource candidate).surfaceBody witnessState = some t} :=
  execution (model rest) candidate 16 256 witnessState (by decide)

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := fixedSource candidate,backend := model rest,pids := fun _ => 0}]
      witnessState := by
  rw [scheduleSafe_singleton]
  exact safe (model rest) candidate 16 256 witnessBounds
    (by rw [x_bound] <;> decide) (by rw [out_bound] <;> decide) witnessState (by decide)

theorem witness_output_cell (rest : Algebra Carrier) (candidate : Bool) :
    (witnessExecution rest candidate).val.mem "out" 0 = Cell.mk .bf16 (value16 (outputWord candidate)) := by
  let r : Fin 16 := ⟨0,by decide⟩
  let j : Fin 256 := ⟨0,by decide⟩
  have read := output_zero (model rest) candidate 16 256 witnessState r.isLt j.isLt
  have value := first_output rest candidate 16 r j rfl
  exact read.trans (congrArg (Cell.mk .bf16) value)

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

#axiomsClean x_bound
#axiomsClean out_bound
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witnessExecution
#axiomsClean witness_safe
#axiomsClean witness_output_cell
#axiomsClean witness_outputs
end
end VeriTile.Triton.FP.LogSoftmax
