import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceFloatPosition

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest fp)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let vadd_2_ptr : RegionName := "vadd_2"
  let vto_copy_16_ptr : RegionName := "vto_copy_16"
  triton {
    r23_z = tl.arange($(rows))
    r23_value = tl.toReal(tl.load($(vadd_2_ptr) + r23_z, dtype=tl.int64))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(rows)])
    tl.store($(vto_copy_16_ptr) + r23_z, r23_value)
  }

theorem source (shifted : Bool) :
    (code 128).surfaceBody = ((SourceLayout.referenceBody shifted).drop 113).take 5 := by
  cases shifted <;> rfl

def evaluate (M : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run M (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (M : Algebra Word) (rows : Nat) (s : State Word) (limits : RegionName → Nat)
    (read : rows ≤ limits "vadd_2") (write : rows ≤ limits "vto_copy_16") :
    Safety.traceSafeList M limits (code rows).surfaceBody s := by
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
    | exact i.isLt.trans_le write

private abbrev backend (rest : Algebra Word) := model (witnessRest (AngleWords.profile rest))

theorem first (rest : Algebra Word) (rows : Nat) (s : State Word) (positive : 0 < rows)
    (shifted : Bool) (input : s.mem "vadd_2" 0 = Cell.mk .int (ReferencePosition.Shift.offset shifted : Int)) :
    (evaluate (backend rest) rows s).val.mem "vto_copy_16" 0 =
      fp (FP.round .fp32 .ieeeValue (ReferencePosition.Shift.offset shifted : Rat)) := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_16" _ _ 0 positive]
  simp only [ofFloat, toFloat, Fin.val_mk, input, Cell.read_same]
  cases shifted <;> rfl

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean first

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceFloatPosition
