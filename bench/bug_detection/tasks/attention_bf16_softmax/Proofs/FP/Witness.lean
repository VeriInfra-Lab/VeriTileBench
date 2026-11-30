import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Rows
import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.Safety
import bench.bug_detection.tasks.attention_bf16_softmax.Proofs.FP.ReadLane
import bench.bug_detection.tasks.attention__sq16.Proofs.FP.Witness

namespace VeriTile.Triton.FP.BF16AttentionSoftmax
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16)
open VeriTile.Triton.FP.FiniteMaskAttention
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def vals (seq : Nat) : (io seq Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>Fin.elim0 i)))
  · exact fun j => value16 (inputQ (j.1.val%128))
  · exact fun j => value16 (inputK seq j.1.val)
  · exact fun j => value16 (inputV seq j.1.val)

theorem bounded (seq : Nat) : (io seq Carrier).InBounds (bounds seq) (vals seq) :=
  VeriTile.Triton.FP.FiniteMaskAttention.witness_in_bounds seq

theorem seed_matches (seq : Nat) :
    (io seq Carrier).InputCells (vals seq) (witnessState seq) := by
  intro i j _
  fin_cases i
  · change (witnessState seq).mem "q" (TileShape.linearIndex [16*seq*128] j) =
      Cell.mk .bf16 (value16 (inputQ (j.1.val%128)))
    simp [witnessState,TileShape.linearIndex,TileShape.product]
  · change (witnessState seq).mem "k" (TileShape.linearIndex [8*seq*128] j) =
      Cell.mk .bf16 (value16 (inputK seq j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]
  · change (witnessState seq).mem "v" (TileShape.linearIndex [8*seq*128] j) =
      Cell.mk .bf16 (value16 (inputV seq j.1.val))
    simp [witnessState,TileShape.linearIndex,TileShape.product]

def actualSource (n : Nat) (candidate : Bool) := source candidate 16 (n+2) 128

theorem safe_invocation (rest : Algebra Carrier) (candidate : Bool) (n : Nat) :
    ScheduleSafe (bounds (n+2)) [{kernel:=actualSource n candidate,backend:=model rest,pids:=fun _=>0}]
      (witnessState (n+2)) := by
  rw [scheduleSafe_singleton]
  exact source_safe rest candidate (n+2) (by omega) (bounds (n+2))
    (by simp [bounds_q]) (by simp [bounds_k]) (by simp [bounds_v]) (by simp [bounds_out]) (witnessState (n+2))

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
  change 0x3ec8=0x3ec9 at bits
  omega

#axiomsClean bounded
#axiomsClean seed_matches
#axiomsClean safe_invocation
#axiomsClean executions_differ
#axiomsClean words_distinct
end
end VeriTile.Triton.FP.BF16AttentionSoftmax
