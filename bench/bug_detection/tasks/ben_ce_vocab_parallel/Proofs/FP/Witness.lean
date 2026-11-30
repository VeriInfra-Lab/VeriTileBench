import bench.bug_detection.tasks.ben_ce_vocab_parallel.Proofs.FP.Values
import bench.bug_detection.tasks.ben_ce_vocab_parallel.IO

namespace VeriTile.Triton.FP.VocabParallel
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15500
set_option maxHeartbeats 9000000

def fixedSource (candidate : Bool) := source candidate 64 512
def io (α : Type) := VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.FP.io α
def admissible {α : Type} := @VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.FP.admissible α
def witnessBounds (q : RegionName) := if q ∈ (io Carrier).buffers then 65536 else 0

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun j => value16 (input16 j.1.val)
  · exact fun _ => (0 : Nat)

theorem witness_admissible : admissible witnessVals := by
  intro r
  change (0 : Nat)<1024
  decide

theorem x_bound : witnessBounds "x"=65536 := by
  simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.core]

theorem target_bound : witnessBounds "target"=65536 := by
  simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.core]

theorem out_bound : witnessBounds "out"=65536 := by
  simp [witnessBounds,io,VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.FP.io,
    VeriTile.Bench.BugDetection.ben_ce_vocab_parallel.IO.core]

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r outside
    simp only [witnessBounds, if_neg outside]
  · intro i j _
    fin_cases i
    · change TileIndex [65536] at j
      change TileShape.linearIndex [65536] j < witnessBounds "x"
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,x_bound] using j.1.isLt
    · change TileIndex [64] at j
      change TileShape.linearIndex [64] j < witnessBounds "target"
      simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,target_bound]
        using j.1.isLt.trans (by decide : (64:Nat)<65536)
  · intro o j _
    fin_cases o
    change TileIndex [64] at j
    change TileShape.linearIndex [64] j < witnessBounds "out"
    simpa only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,out_bound]
      using j.1.isLt.trans (by decide : (64:Nat)<65536)
  · intro k
    fin_cases k

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j _
  fin_cases i
  · change TileIndex [65536] at j
    change witnessState.mem "x" (TileShape.linearIndex [65536] j) =
      Cell.mk .bf16 (value16 (input16 j.1.val))
    simp [witnessState, TileShape.linearIndex, TileShape.product]
  · change TileIndex [64] at j
    change witnessState.mem "target" (TileShape.linearIndex [64] j) = Cell.mk .nat 0
    simp [witnessState]

def witnessExecution (rest : Algebra Carrier) (candidate : Bool) :
    {t : State Carrier // run (model rest) (fixedSource candidate).surfaceBody witnessState = some t} :=
  execution (model rest) candidate 64 512 witnessState (by decide)

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := fixedSource candidate,backend := model rest,pids := fun _ => 0}]
      witnessState := by
  rw [scheduleSafe_singleton]
  exact safe (model rest) candidate 64 512 witnessState (by decide) witnessBounds
    (by rw [x_bound] <;> decide) (by rw [target_bound] <;> decide) (by rw [out_bound] <;> decide)
    (fun r => by rw [target_zero] <;> decide)

theorem witness_output_cell (rest : Algebra Carrier) (candidate : Bool) :
    (witnessExecution rest candidate).val.mem "out" 0 = Cell.mk .bf16 (value16 (outputWord candidate)) := by
  let r : Fin 64 := ⟨0,by decide⟩
  have read := output_cell (model rest) candidate 64 512 witnessState (by decide) r
  exact read.trans (congrArg (Cell.mk .bf16) (output_word rest candidate 64 r))

theorem output_distinct : Cell.mk .bf16 (value16 (outputWord Bool.false)) ≠
    Cell.mk .bf16 (value16 (outputWord Bool.true)) := by
  intro equal
  have words := congrArg (fun c : Cell Carrier => (Cell.read .bf16 c).1.bits.toNat) equal
  change 0x3f80=0x4000 at words
  omega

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

#axiomsClean witness_admissible
#axiomsClean output_distinct
#axiomsClean x_bound
#axiomsClean target_bound
#axiomsClean out_bound
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean witnessExecution
#axiomsClean witness_safe
#axiomsClean witness_output_cell
#axiomsClean witness_outputs
end
end VeriTile.Triton.FP.VocabParallel
