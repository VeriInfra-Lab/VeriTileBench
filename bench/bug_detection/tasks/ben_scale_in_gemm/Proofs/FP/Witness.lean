import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Rows
import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Safety
import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.ReadLane
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.Witness
import bench.bug_detection.tasks.ben_scale_in_gemm.IO

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def interface (α : Type) := VeriTile.Bench.BugDetection.ben_scale_in_gemm.IO.FP.io α
def admitted {α : Type} := @VeriTile.Bench.BugDetection.ben_scale_in_gemm.IO.FP.admissible α
def bounds := VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.witnessBounds

def vals : (interface Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j => value16 (inputQ Bool.false (j.1.val%128))
  · exact fun j => value16 (inputK 16 j.1.val)
  · exact fun j => value16 (inputV 16 j.1.val)

theorem bounded : (interface Carrier).InBounds bounds vals :=
  VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.witness_in_bounds

theorem seed_matches : (interface Carrier).InputCells vals (witnessState 16) := by
  intro i j _
  fin_cases i
  · change (witnessState 16).mem "q" (TileShape.linearIndex [32768] j) =
      Cell.mk .bf16 (value16 (inputQ Bool.false (j.1.val%128)))
    simp [witnessState,TileShape.linearIndex,TileShape.product]
  · change (witnessState 16).mem "k" (TileShape.linearIndex [32768] j) =
      Cell.mk .bf16 (value16 (inputK 16 j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]
  · change (witnessState 16).mem "v" (TileShape.linearIndex [32768] j) =
      Cell.mk .bf16 (value16 (inputV 16 j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]

def actualSource (n : Nat) (candidate : Bool) := source candidate 16 (n+2) 128

theorem safe_invocation (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe bounds [{kernel:=actualSource 14 candidate,backend:=model rest,pids:=fun _=>0}]
      (witnessState 16) := by
  rw [scheduleSafe_singleton]
  apply source_safe rest candidate bounds
  all_goals simp [bounds,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.witnessBounds,
    VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.io,
    VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.IO.FP.io,VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.IO.core]

theorem executions_differ (rest : Algebra Carrier) (n : Nat) :
    ∃ left right,
      runSchedule [{kernel := actualSource n Bool.false,backend := model rest,pids := fun _ => 0}]
        (witnessState (n+2)) = some left ∧
      runSchedule [{kernel := actualSource n Bool.true,backend := model rest,pids := fun _ => 0}]
        (witnessState (n+2)) = some right ∧
      left.mem "out" 2048=Cell.mk .bf16 (value16 (result16 Bool.false)) ∧
      right.mem "out" 2048=Cell.mk .bf16 (value16 (result16 Bool.true)) := by
  let initial := witnessState (n+2)
  have positive : 0<n+2 := by omega
  let left := execution rest Bool.false 16 (n+2) 128 positive initial
  let right := execution rest Bool.true 16 (n+2) 128 positive initial
  refine ⟨left.val,right.val,?_,?_,?_,?_⟩
  · rw [runSchedule_singleton]
    exact left.property
  · rw [runSchedule_singleton]
    exact right.property
  · exact (read_lane rest Bool.false n positive initial).trans (congrArg (Cell.mk .bf16) (lane_result rest Bool.false n))
  · exact (read_lane rest Bool.true n positive initial).trans (congrArg (Cell.mk .bf16) (lane_result rest Bool.true n))

theorem words_distinct :
    Cell.mk .bf16 (value16 (result16 Bool.false))≠Cell.mk .bf16 (value16 (result16 Bool.true)) := by
  intro equal
  have bits := congrArg (fun c : Cell Carrier => (Cell.read .bf16 c).1.bits.toNat) equal
  change 0x3edb=0x3edc at bits
  omega

#axiomsClean bounded
#axiomsClean seed_matches
#axiomsClean safe_invocation
#axiomsClean executions_differ
#axiomsClean words_distinct
end
end VeriTile.Triton.FP.ScaleInGemm
