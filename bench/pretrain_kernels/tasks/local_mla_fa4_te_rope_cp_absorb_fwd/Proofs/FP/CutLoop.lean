import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RankLoop
import VeriTile.Triton.Core.DiscreteReduction

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CutLoop

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open Positions (position width inverse)
open RankLoop (inputWords caps)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 1300000
attribute [local irreducible] Positions.position Positions.inverse

structure Registers extends RankLoop.Registers where
  selected : RegName
  value : RegName
  cutoff : RegName

def indexRegisters : Registers := ⟨RankLoop.indexRegisters, "r19_selected", "r19_value", "r19_cutoff"⟩
def valueRegisters : Registers := ⟨RankLoop.valueRegisters, "r18_selected", "r18_value", "r18_cutoff"⟩

def chosen : Values Word .bool [width, width] :=
  fun i => decide (i.2.1 = inverse i.1)

def counted (cur : Nat) : Values Word .int [width] :=
  fun i => Int.ofNat (min cur (inverse i.1).val)

structure Ready (regs : Registers) (s : State Word) (cur : Nat) : Prop where
  input : inputWords s
  rows : s.regs .nat [width] regs.rows = some (fun i => i.1.val)
  lanes : s.regs .nat [width] regs.lanes = some (fun i => i.1.val)
  selected : s.regs .bool [width,width] regs.selected = some chosen
  count : s.regs .int [width] regs.value = some (counted cur)

theorem chosen_rank (i : TileIndex [width,width]) :
    decide (position i.2.1 = Int.ofNat i.1.val) = chosen i := by
  simp only [chosen, Positions.selected]

private theorem one_count {n : Nat} (hit : Fin n) (flag : Bool) :
    TileShape.boolCount32 (fun lane => decide (lane = hit) && flag) =
      if flag then 1 else 0 := by
  cases flag
  · simp [TileShape.boolCount32]
  · have one : (∑ lane : Fin n, if lane = hit then (1 : Nat) else 0) = 1 := by
      classical
      rw [Finset.sum_eq_single hit]
      · simp
      · intro lane _ distinct
        simp [distinct]
      · simp
    simp [TileShape.boolCount32, one]

private theorem next_min (cur mark : Nat) :
    Int.ofNat (min cur mark) + Int.ofNat (if cur < mark then 1 else 0) =
      Int.ofNat (min (cur + 1) mark) := by
  by_cases h : cur < mark
  · rw [if_pos h, Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left (Nat.succ_le_of_lt h)]
    exact (Int.natCast_add cur 1).symm
  · have le : mark ≤ cur := Nat.le_of_not_gt h
    rw [if_neg h, Nat.min_eq_right le, Nat.min_eq_right (le.trans (Nat.le_succ cur))]
    rfl

private theorem normalize_mask {n : Nat} (hit : Fin n) (cur : Nat) :
    (fun lane : Fin n => decide (lane = hit) && decide (cur < lane.val)) =
      (fun lane : Fin n => decide (lane = hit) && decide (cur < hit.val)) := by
  funext lane
  by_cases same : lane = hit <;> simp [same]

theorem counted_next (cur : Nat) (row : TileIndex [width]) :
    counted cur row + Int.ofNat
      (TileShape.discreteBoolSum (shape := [width,width]) 1 Bool.false
        (fun i => chosen i && decide (cur < i.2.1.val)) row) = counted (cur + 1) row := by
  change Int.ofNat (min cur (inverse row.1).val) + Int.ofNat
    (TileShape.boolCount32 (fun lane => decide (lane = inverse row.1) && decide (cur < lane.val))) =
      Int.ofNat (min (cur + 1) (inverse row.1).val)
  rw [normalize_mask, one_count]
  simpa only [decide_eq_true_eq] using next_min cur (inverse row.1).val

theorem inverse_buffer (regs : Registers) (s : State Word) (ready : Ready regs s width) :
    s.regs .int [width] regs.value = some (fun i => Int.ofNat (inverse i.1).val) := by
  rw [ready.count]
  congr 1
  funext i
  simp [counted, Nat.min_eq_right (Nat.le_of_lt (inverse i.1).isLt)]

theorem execute (M : Algebra Word) (regs : Registers) (code : List ComputeStmt)
    (advance : ∀ cur s, cur < width → Ready regs s cur →
      ∃ t, Trace M caps code (s.setReg regs.cutoff .nat [] (fun _ => cur)) t ∧ Ready regs t (cur + 1))
    (cur : Nat) (inside : cur ≤ width) (s : State Word) (ready : Ready regs s cur) :
    ∃ t, range M regs.cutoff cur width 1 code s = some t ∧
      Safety.rangeSafe M caps regs.cutoff cur width 1 code s ∧ Ready regs t width :=
  RankLoop.range_checked M caps regs.cutoff code width (fun cur s => Ready regs s cur)
    advance cur inside s ready

#axiomsClean chosen_rank
#axiomsClean counted_next
#axiomsClean inverse_buffer
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CutLoop
