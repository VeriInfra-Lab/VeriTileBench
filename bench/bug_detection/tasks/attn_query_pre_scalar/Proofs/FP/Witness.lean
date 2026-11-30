import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.ProbabilityValues
import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.GenericFrames
import bench.bug_detection.tasks.attn_query_pre_scalar.Proofs.FP.FullSafety
namespace VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def io (α : Type) := VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.admissible α
def source (useCandidateScale : Bool) := Generic.source useCandidateScale 16 16 128

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j=>value16 (qPayload j.1.val)
  · exact fun j=>value16 (kPayload j.1.val)
  · exact fun j=>value16 (vPayload j.1.val)

def witnessBounds (q : RegionName) := if q∈(io Carrier).buffers then 32768 else 0

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j < witnessBounds "q"
      have bound : witnessBounds "q"=32768 := by
        simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.io,
          VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.core]
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j < witnessBounds "k"
      have bound : witnessBounds "k"=32768 := by
        simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.io,
          VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.core]
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
    · change TileIndex [32768] at j
      change TileShape.linearIndex [32768] j < witnessBounds "v"
      have bound : witnessBounds "v"=32768 := by
        simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.io,
          VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.core]
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [32768] at j
    change TileShape.linearIndex [32768] j < witnessBounds "out"
    have bound : witnessBounds "out"=32768 := by
      simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.io,
        VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.core]
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,bound] using j.1.isLt
  · intro k j active
    fin_cases k

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  · change Cell.mk .bf16 (value16 (qPayload (TileShape.linearIndex [32768] j)))=
      Cell.mk .bf16 (value16 (qPayload j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (value16 (kPayload (TileShape.linearIndex [32768] j)))=
      Cell.mk .bf16 (value16 (kPayload j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
  · change Cell.mk .bf16 (value16 (vPayload (TileShape.linearIndex [32768] j)))=
      Cell.mk .bf16 (value16 (vPayload j.1.val))
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem witness_safe (rest : Algebra Carrier) (useCandidateScale : Bool) :
    ScheduleSafe witnessBounds [{kernel:=source useCandidateScale,backend:=profile rest,pids:=fun _=>0}] witnessState := by
  rw [scheduleSafe_singleton]
  apply Generic.source_safe (profile rest) (dotOracle rest) (dot_support rest) useCandidateScale witnessBounds
  all_goals simp [witnessBounds,io,VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.FP.io,
    VeriTile.Bench.BugDetection.attn_query_pre_scalar.IO.core]

theorem witness_run (rest : Algebra Carrier) (useCandidateScale : Bool) :
    ∃ t, runSchedule [{kernel:=source useCandidateScale,backend:=profile rest,pids:=fun _=>0}] witnessState=some t ∧
      t.mem "out" 2048 = Cell.mk .bf16 (value16 (resultWord useCandidateScale)) := by
  let state := Generic.execution (profile rest) (dotOracle rest) (dot_support rest)
    useCandidateScale 16 16 128 (by decide) witnessState
  let position : TileIndex [16, 128] := ((1 : Fin 16), (0 : Fin 128), PUnit.unit)
  have first := Generic.execution_first (profile rest) (dotOracle rest) (dot_support rest)
    useCandidateScale 15 16 128 (by decide) (by decide) position witnessState
  have observed : state.val.mem "out" 2048 = Cell.mk .bf16
      (Generic.resultValues (profile rest) (dotOracle rest) (dot_support rest)
        useCandidateScale witnessState.mem 16 128 0 position) := by
    have addr : Generic.headOffset 16 128 0 position = 2048 := by decide +kernel
    rw [addr] at first
    exact first
  refine ⟨state.val, ?_, observed.trans (congrArg (Cell.mk .bf16) (output_value rest useCandidateScale))⟩
  rw [runSchedule_singleton]
  exact state.property

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
      runSchedule [{kernel:=source Bool.false,backend:=profile rest,pids:=fun _=>0}] witnessState=some left ∧
      runSchedule [{kernel:=source Bool.true,backend:=profile rest,pids:=fun _=>0}] witnessState=some right ∧
      left.mem "out" 2048=Cell.mk .bf16 (value16 (resultWord Bool.false)) ∧
      right.mem "out" 2048=Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  obtain ⟨left,leftRun,leftCell⟩ := witness_run rest Bool.false
  obtain ⟨right,rightRun,rightCell⟩ := witness_run rest Bool.true
  exact ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩

#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witness_safe
#axiomsClean witness_run
#axiomsClean witness_outputs
end
end VeriTile.Bench.BugDetection.attn_query_pre_scalar.SourceGraph
