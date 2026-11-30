import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Index

def code (rows : Nat) : ComputeKernel :=
  let vcat_ptr : RegionName := "vcat"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = tl.where(r16_z < $(48), tl.cast((r16_z - $(0)), tl.int64), tl.where(r16_z < $(64), tl.cast((r16_z - $(48)), tl.int64), tl.cast((r16_z - $(64)), tl.int64)))
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vcat_ptr) + r16_z, r16_value)
  }

theorem source (shifted : Bool) :
    (code 128).surfaceBody = ((SourceLayout.referenceBody shifted).drop 80).take 4 := by
  cases shifted <;> rfl

def evaluate (M : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run M (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (M : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (out : rows ≤ limits "vcat") :
    Safety.traceSafeList M limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    exact i.isLt.trans_le out

theorem first (M : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows) :
    (evaluate M rows s).val.mem "vcat" 0 = Cell.mk .int 0 := by
  simp only [evaluate]
  rw [dense_at rows "vcat" _ _ 0 positive]
  rfl

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first

end Index

namespace Shift

def offset (shifted : Bool) : Nat := if shifted then 2 else 0

def code (rows start : Nat) : ComputeKernel :=
  let vcat_ptr : RegionName := "vcat"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r17_z = tl.arange($(rows))
    r17_value = (tl.load($(vcat_ptr) + r17_z, dtype=tl.int64) + tl.full([], $(start), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(rows)])
    tl.store($(vadd_2_ptr) + r17_z, r17_value)
  }

theorem source (shifted : Bool) :
    (code 128 (offset shifted)).surfaceBody = SourceLayout.referencePosition shifted := by
  cases shifted <;> rfl

def evaluate (M : Algebra Word) (rows start : Nat) (state : State Word) :
    {t : State Word // run M (code rows start).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (M : Algebra Word) (rows start : Nat) (state : State Word) (limits : RegionName → Nat)
    (read : rows ≤ limits "vcat") (out : rows ≤ limits "vadd_2") :
    Safety.traceSafeList M limits (code rows start).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le read
    | exact i.isLt.trans_le out

theorem first (M : Algebra Word) (rows : Nat) (shifted : Bool) (s : State Word) (positive : 0 < rows)
    (position : s.mem "vcat" 0 = Cell.mk .int 0) :
    (evaluate M rows (offset shifted) s).val.mem "vadd_2" 0 = Cell.mk .int (offset shifted : Int) := by
  simp only [evaluate]
  rw [dense_at rows "vadd_2" _ _ 0 positive]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Fin.val_mk, position]
  cases shifted <;> rfl

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first

end Shift

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition
