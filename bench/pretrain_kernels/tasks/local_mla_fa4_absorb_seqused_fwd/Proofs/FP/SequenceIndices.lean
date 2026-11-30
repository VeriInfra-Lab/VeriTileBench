import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.SequenceIndices

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Position

def code (rows : Nat) : ComputeKernel :=
  let vcat_ptr : RegionName := "vcat"
  triton {
    r16_z = tl.arange($(rows))
    r16_value = tl.where(r16_z < $(96), tl.cast((r16_z - $(0)), tl.int64), tl.where(r16_z < $(192), tl.cast((r16_z - $(96)), tl.int64), tl.cast((r16_z - $(192)), tl.int64)))
    r16_value = tl.broadcast_to(r16_value, [$(rows)])
    tl.store($(vcat_ptr) + r16_z, r16_value)
  }
theorem source : (code 288).surfaceBody = (Kernels.original.surfaceBody.drop 80).take 4 := rfl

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

#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
end Position

namespace Selection

def code (rows : Nat) : ComputeKernel :=
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r38_z = tl.arange($(rows))
    r38_value = tl.where(r38_z < $(32), (tl.full([], $(64), dtype=tl.int64) + tl.cast((r38_z - $(0)), tl.int64)), tl.where(r38_z < $(64), (tl.full([], $(128), dtype=tl.int64) + tl.cast((r38_z - $(32)), tl.int64)), (tl.full([], $(192), dtype=tl.int64) + tl.cast((r38_z - $(64)), tl.int64))))
    r38_value = tl.broadcast_to(r38_value, [$(rows)])
    tl.store($(vcat_4_ptr) + r38_z, r38_value)
  }
theorem source : (code 96).surfaceBody = (Kernels.original.surfaceBody.drop 182).take 4 := rfl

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
    (out : rows ≤ limits "vcat_4") :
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

theorem selected (M : Algebra Word) (s : State Word) :
    (evaluate M 96 s).val.mem "vcat_4" 64 = Cell.mk .int 192 := by
  simp only [evaluate]
  rw [dense_at 96 "vcat_4" _ _ 64 (by decide)]
  rfl

#axiomsClean selected
#axiomsClean source
#axiomsClean evaluate
#axiomsClean safe
end Selection

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.SequenceIndices
