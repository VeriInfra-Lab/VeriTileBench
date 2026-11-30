import bench.bug_detection.tasks.attention__sq16.Proofs.FP.GenericFrames
namespace VeriTile.Triton.FP.FiniteMaskAttention.Generic
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

theorem body_first (rest : Algebra Carrier) (dot : DotOracle) (supported : DotSupport rest dot)
    (candidate : Bool) (heads seq depth : Nat)
    (seqPositive : 0<seq) (headsPositive : 0<heads) (depthPositive : 0<depth)
    (initial : State Carrier) (ready : Ready rest dot supported seq depth initial) :
    (bodyExecution rest dot supported candidate heads seq depth 0 seqPositive initial ready).val.mem "out" 0 =
      Cell.mk .bf16 (resultValues rest dot supported candidate initial.mem seq depth 0
        (⟨0,seqPositive⟩,⟨0,depthPositive⟩,PUnit.unit)) := by
  rw [body_memory]
  have read := State.scatter_readback "out" (headOffset heads depth 0)
    (fun i=>Cell.mk .bf16 (resultValues rest dot supported candidate initial.mem seq depth 0 i)) initial
    ((⟨0,seqPositive⟩:Fin seq),(⟨0,depthPositive⟩:Fin depth),PUnit.unit)
    (headOffset_injective heads seq depth 0 headsPositive depthPositive)
  simpa only [headOffset,Fin.val_mk,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using read

theorem later_heads_preserve_first (rest : Algebra Carrier) (dot : DotOracle)
    (supported : DotSupport rest dot) (candidate : Bool) (heads seq depth start count : Nat)
    (seqPositive : 0<seq) (depthPositive : 0<depth) (after : 0<start)
    (initial : State Carrier) (ready : Ready rest dot supported seq depth initial) :
    (loopExecution rest dot supported candidate heads seq depth start count seqPositive initial ready).val.mem "out" 0 =
      initial.mem "out" 0 := by
  induction count generalizing start initial with
  | zero => rfl
  | succ count ih =>
    let next := bodyExecution rest dot supported candidate heads seq depth start seqPositive initial ready
    let nextReady := body_ready rest dot supported candidate heads seq depth start seqPositive initial ready
    change (loopExecution rest dot supported candidate heads seq depth (start+1) count seqPositive next.val nextReady).val.mem "out" 0 = _
    refine (ih (start+1) (by omega) next.val nextReady).trans ?_
    apply body_frame
    right
    intro i equal
    have headPositive : 0 < i.1.val*heads+start := by omega
    have product := Nat.mul_pos headPositive depthPositive
    simp only [headOffset] at equal
    omega

theorem execution_first (rest : Algebra Carrier) (dot : DotOracle) (supported : DotSupport rest dot)
    (candidate : Bool) (tailHeads seq depth : Nat) (seqPositive : 0<seq) (depthPositive : 0<depth)
    (initial : State Carrier) :
    (execution rest dot supported candidate (tailHeads+1) seq depth seqPositive initial).val.mem "out" 0 =
      Cell.mk .bf16 (resultValues rest dot supported candidate initial.mem seq depth 0
        (⟨0,seqPositive⟩,⟨0,depthPositive⟩,PUnit.unit)) := by
  let pre := setupExecution rest dot supported seq depth initial
  have preReady := setup_ready rest dot supported seq depth initial
  let next := bodyExecution rest dot supported candidate (tailHeads+1) seq depth 0 seqPositive pre.val preReady
  have nextReady := body_ready rest dot supported candidate (tailHeads+1) seq depth 0 seqPositive pre.val preReady
  change (loopExecution rest dot supported candidate (tailHeads+1) seq depth 1 tailHeads seqPositive next.val nextReady).val.mem "out" 0 = _
  have result := (later_heads_preserve_first rest dot supported candidate (tailHeads+1) seq depth 1 tailHeads
    seqPositive depthPositive (by decide) next.val nextReady).trans
    (body_first rest dot supported candidate (tailHeads+1) seq depth seqPositive (by omega) depthPositive pre.val preReady)
  exact result

#axiomsClean body_first
#axiomsClean later_heads_preserve_first
#axiomsClean execution_first
end
end VeriTile.Triton.FP.FiniteMaskAttention.Generic
