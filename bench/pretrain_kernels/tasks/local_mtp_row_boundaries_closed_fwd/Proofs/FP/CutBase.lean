import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.SortBase

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.discreteBoolSum

def selected {α : Type} (n : Nat) (flags : Lane→Bool) : Values α .bool [n,127] :=
  fun j=>decide (rank flags j.2.1=j.1.val)

def cutValues {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) (cur : Nat) :
    Values α .int [n] := fun j=>Int.ofNat (indexPrefix flags ⟨j.1.val,j.1.isLt.trans_le fits⟩ cur)

structure CutReady {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (r : SortRegisters) (s : State α)
    (flags : Lane→Bool) (cur : Nat) : Prop where
  row : s.regs .nat [n] r.row=some (fun i=>i.1.val)
  lane : s.regs .nat [127] r.lane=some (fun i=>i.1.val)
  selected : s.regs .bool [n,127] r.selected=some (selected n flags)
  count : s.regs .int [n] r.count=some (cutValues n fits flags cur)

theorem cutValues_zero {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) :
    (@cutValues α n fits flags 0)=(fun _=>0) := by
  funext j
  simp [cutValues,indexPrefix]

theorem discrete_cut {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) (cutoff : Nat)
    (j : TileIndex [n]) :
    TileShape.discreteBoolSum (shape := [n,127]) 1 Bool.false
      (fun i => (@selected α n flags) i && decide (cutoff < i.2.1.val)) j =
      cutAt flags ⟨j.1.val,j.1.isLt.trans_le fits⟩ cutoff := by
  rw [TileShape.discreteBoolSum]
  unfold cutAt
  change TileShape.boolCount32 (fun i : Lane =>
    decide (rank flags i=j.1.val) && decide (cutoff < i.val)) =
      TileShape.boolCount32 (fun i : Lane => decide (rank flags i=j.1.val ∧ cutoff < i.val))
  apply congrArg (@TileShape.boolCount32 127)
  funext i
  by_cases a : rank flags i=j.1.val <;> by_cases b : cutoff < i.val <;> simp [a,b]

theorem cut_step_math {α : Type} (n : Nat) (fits : n≤127) (flags : Lane→Bool) (cutoff : Nat)
    (j : TileIndex [n]) :
    (@cutValues α n fits flags cutoff) j +
      Int.ofNat (TileShape.discreteBoolSum (shape := [n,127]) 1 Bool.false
        (fun i => (@selected α n flags) i && decide (cutoff < i.2.1.val)) j) =
      (@cutValues α n fits flags (cutoff+1)) j := by
  rw [discrete_cut (α := α) n fits flags cutoff j]
  simp only [cutValues, indexPrefix_succ, Int.ofNat_eq_natCast, Int.natCast_add]

#axiomsClean cut_step_math

end
end VeriTile.Triton.FP.MTPBoundary
