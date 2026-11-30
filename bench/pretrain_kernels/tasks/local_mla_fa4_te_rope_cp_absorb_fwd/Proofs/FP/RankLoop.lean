import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Positions
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open WitnessInput (positions)
open Positions (position width)

set_option maxRecDepth 27000
set_option maxHeartbeats 16000000

/-- The two passes differ only in their register names and final stores. -/
structure Registers where
  rows : RegName
  lanes : RegName
  data : RegName
  ranks : RegName
  other : RegName

def indexRegisters : Registers := ⟨"r19_z", "r19_lane", "r19_row_values", "r19_rank", "r19_other"⟩
def valueRegisters : Registers := ⟨"r18_z", "r18_lane", "r18_row_values", "r18_rank", "r18_other"⟩

abbrev dataBuffer : RegionName := "constantee33028f0f"
abbrev caps := BufferBounds.bounds

def inputWords (s : State Word) : Prop :=
  ∀ lane : Fin width, s.mem dataBuffer lane.val = Cell.mk .int (position lane)

def counted (cur : Nat) (lane : Fin width) : Int :=
  ((List.range cur).countP (fun other =>
    decide (positions.getD other 0 < position lane ∨
      (positions.getD other 0 = position lane ∧ other < lane.val))) : Int)

theorem counted_next (cur : Nat) (lane : Fin width) :
    counted (cur + 1) lane = counted cur lane +
      if positions.getD cur 0 < position lane ∨
          (positions.getD cur 0 = position lane ∧ cur < lane.val) then 1 else 0 := by
  classical
  by_cases h : positions.getD cur 0 < position lane ∨
      (positions.getD cur 0 = position lane ∧ cur < lane.val) <;>
    simp [counted, List.range_succ, List.countP_append, h]

def rankWords (cur : Nat) : Values Word .int [width, width] :=
  fun i => counted cur i.2.1

def inputData : Values Word .int [1, width] := fun i => position i.2.1

structure Ready (regs : Registers) (s : State Word) (cur : Nat) : Prop where
  input : inputWords s
  rows : s.regs .nat [width] regs.rows = some (fun i => i.1.val)
  lanes : s.regs .nat [width] regs.lanes = some (fun i => i.1.val)
  data : s.regs .int [1, width] regs.data = some inputData
  ranks : s.regs .int [width, width] regs.ranks = some (rankWords cur)

private theorem finish_rank (i : TileIndex [width,width]) :
    rankWords width i = position i.2.1 := Positions.rank _

theorem rank_buffer (regs : Registers) (s : State Word) (ready : Ready regs s width) :
    s.regs .int [width,width] regs.ranks = some (fun i => position i.2.1) := by
  rw [ready.ranks]
  exact congrArg some (funext finish_rank)

/-- Thread a proved per-iteration transition through the registered range. -/
theorem range_checked (M : Algebra Word) (bound : RegionName → Nat) (index : RegName)
    (code : List ComputeStmt) (limit : Nat) (invariant : Nat → State Word → Prop)
    (advance : ∀ cur s, cur < limit → invariant cur s →
      ∃ t, Trace M bound code (s.setReg index .nat [] (fun _ => cur)) t ∧ invariant (cur + 1) t)
    (cur : Nat) (inside : cur ≤ limit) (s : State Word) (ready : invariant cur s) :
    ∃ t, range M index cur limit 1 code s = some t ∧
      Safety.rangeSafe M bound index cur limit 1 code s ∧ invariant limit t := by
  by_cases h : cur < limit
  · obtain ⟨middle, ran, next⟩ := advance cur s h ready
    obtain ⟨last, tailRun, tailSafe, tailReady⟩ := range_checked M bound index code limit invariant advance (cur + 1) (by omega) middle next
    refine ⟨last, ?_, ?_, tailReady⟩
    · rw [range.eq_1]
      simp [h, ran.ran, tailRun]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero, if_false, h, if_true, ran.ran]
      exact ⟨ran.safe, tailSafe⟩
  · have same : cur = limit := by omega
    subst cur
    refine ⟨s, ?_, ?_, ready⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by limit - cur
decreasing_by omega

theorem execute (M : Algebra Word) (regs : Registers) (code : List ComputeStmt)
    (advance : ∀ cur s, cur < width → Ready regs s cur →
      ∃ t, Trace M caps code (s.setReg regs.other .nat [] (fun _ => cur)) t ∧ Ready regs t (cur + 1))
    (cur : Nat) (inside : cur ≤ width) (s : State Word) (ready : Ready regs s cur) :
    ∃ t, range M regs.other cur width 1 code s = some t ∧
      Safety.rangeSafe M caps regs.other cur width 1 code s ∧ Ready regs t width :=
  range_checked M caps regs.other code width (fun cur s => Ready regs s cur) advance cur inside s ready

#axiomsClean range_checked
#axiomsClean counted_next
#axiomsClean rank_buffer
#axiomsClean execute

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop
