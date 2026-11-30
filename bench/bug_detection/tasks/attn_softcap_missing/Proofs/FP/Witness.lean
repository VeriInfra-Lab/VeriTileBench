import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.ProbabilityValues
import bench.bug_detection.tasks.attn_softcap_missing.Proofs.FP.FullSafety
namespace VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def io (α : Type) := VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.admissible α
def source (fill : Bool) := Generic.source fill 16 64 128

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j=>value16 (qPayload j.1.val)
  · exact fun j=>value16 (keyPayload j.1.val)
  · exact fun j=>value16 (vPayload j.1.val)

def witnessBounds (q : RegionName) := if q∈(io Carrier).buffers then 131072 else 0

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j < witnessBounds "q"
      have bound : witnessBounds "q"=131072 := by
        simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.io,
          VeriTile.Bench.BugDetection.attn_softcap_missing.IO.core]
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j < witnessBounds "k"
      have bound : witnessBounds "k"=131072 := by
        simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.io,
          VeriTile.Bench.BugDetection.attn_softcap_missing.IO.core]
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
    · change TileIndex [131072] at j
      change TileShape.linearIndex [131072] j < witnessBounds "v"
      have bound : witnessBounds "v"=131072 := by
        simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.io,
          VeriTile.Bench.BugDetection.attn_softcap_missing.IO.core]
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [131072] at j
    change TileShape.linearIndex [131072] j < witnessBounds "out"
    have bound : witnessBounds "out"=131072 := by
      simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.io,
        VeriTile.Bench.BugDetection.attn_softcap_missing.IO.core]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
  · intro k j active
    fin_cases k

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  · change Cell.mk .bf16 (value16 (qPayload (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (value16 (qPayload j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (value16 (keyPayload (TileShape.linearIndex [131072] j))) =
      Cell.mk .bf16 (value16 (keyPayload j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (value16 (vPayload (TileShape.linearIndex [131072] j)))=
      Cell.mk .bf16 (value16 (vPayload j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem witness_safe (rest : Algebra Carrier) (fill : Bool) :
    ScheduleSafe witnessBounds [{kernel:=source fill,backend:=model rest,pids:=fun _=>0}] witnessState := by
  rw [scheduleSafe_singleton]
  apply Generic.source_safe (model rest) (dotOracle rest) (dot_support rest) fill witnessBounds
  all_goals simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_softcap_missing.IO.FP.io,
    VeriTile.Bench.BugDetection.attn_softcap_missing.IO.core]

def witnessExecution (rest : Algebra Carrier) (fill : Bool) :
    {final : State Carrier // run (model rest) (source fill).surfaceBody witnessState = some final} :=
  Generic.execution (model rest) (dotOracle rest) (dot_support rest) fill 16 64 128 (by decide) witnessState

theorem output_cell (rest : Algebra Carrier) (fill : Bool) :
    (witnessExecution rest fill).val.mem "out" 0=Cell.mk .bf16 (value16 (resultWord16 fill)) := by
  have readback:=Generic.execution_zero (model rest) (dotOracle rest) (dot_support rest) fill
    15 64 128 (by decide) (by decide) witnessState
  exact readback.trans (congrArg (Cell.mk .bf16) (output_value rest fill))

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel:=source Bool.false,backend:=model rest,pids:=fun _=>0}] witnessState=some left ∧
      runSchedule [{kernel:=source Bool.true,backend:=model rest,pids:=fun _=>0}] witnessState=some right ∧
      left.mem "out" 0=Cell.mk .bf16 (value16 one16) ∧
      right.mem "out" 0=Cell.mk .bf16 (value16 (resultWord16 Bool.true)) := by
  refine ⟨(witnessExecution rest Bool.false).val,(witnessExecution rest Bool.true).val,?_,?_,
    output_cell rest Bool.false,output_cell rest Bool.true⟩
  · rw [runSchedule_singleton]
    exact (witnessExecution rest Bool.false).property
  · rw [runSchedule_singleton]
    exact (witnessExecution rest Bool.true).property
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_safe
#axiomsClean witnessExecution
#axiomsClean output_cell
#axiomsClean witness_outputs
end
end VeriTile.Bench.BugDetection.attn_softcap_missing.SourceGraph
