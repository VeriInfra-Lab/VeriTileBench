import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NumericalModel
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.FirstRow
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value32 zero32 one32 inf32)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def oldForwardSoftmaxTileAddress (z lane : Nat) : Nat := ((((z / 262144) % 2) * 262144) + (((z / 16384) % 16) * 16384) + (((z / 128) % 128) * 128) + (lane % 128))
def oldForwardSoftmaxQueryAddress (z : Nat) : Nat := ((((z / 262144) % 2) * 262144) + (((z / 16384) % 16) * 16384) + (((z / 128) % 128) * 128) + (z % 128))

theorem oldForwardSoftmax_tile_bound (z lane : Nat) : oldForwardSoftmaxTileAddress z lane < 524288 := by
  unfold oldForwardSoftmaxTileAddress
  omega
theorem oldForwardSoftmax_query_bound (z : Nat) : oldForwardSoftmaxQueryAddress z < 524288 := by
  unfold oldForwardSoftmaxQueryAddress
  omega

def oldForwardSoftmaxRows (n : Nat) (s : State Carrier) : Values Carrier .real [n,128] :=
  fun i=>(s.mem "vto_copy" (oldForwardSoftmaxTileAddress i.1.val i.2.1.val)).read .real

def oldForwardSoftmaxRaw (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) : Carrier :=
  let rows := oldForwardSoftmaxRows n s
  let maxKeep := M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.true rows
  let weights : Values Carrier .real [n,128] := fun i=>
    M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub (rows i) (maxKeep (i.1,0,PUnit.unit)))
  let total := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false weights
  let maxDrop := M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.false rows
  let raw := M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub
    ((s.mem "vto_copy" (oldForwardSoftmaxQueryAddress j.val)).read .real) (maxDrop (j,PUnit.unit)))
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .div raw (total (j,PUnit.unit)))

def oldForwardSoftmaxRun (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M (oldForwardSoftmaxWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldForwardSoftmaxWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex, TileShape.axisDim, Nat.zero_lt_succ]
  rfl

theorem oldForwardSoftmax_safe (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (b : RegionName→Nat) (input : 524288≤b "vto_copy") (output : n≤b "vsoftmax") :
    Safety.traceSafeList M b (oldForwardSoftmaxWidth n).surfaceBody s := by
  simp [oldForwardSoftmaxWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex, TileShape.axisDim, Nat.zero_lt_succ]
  constructor
  · intro i j
    exact (oldForwardSoftmax_tile_bound i.val j.val).trans_le input
  · constructor
    · intro i
      exact (oldForwardSoftmax_query_bound i.val).trans_le input
    · intro i
      exact i.isLt.trans_le output

theorem oldForwardSoftmax_cell (n : Nat) (M : Algebra Carrier) (loads : M.fp32Load=id)
    (s : State Carrier) (j : Fin n) :
    (oldForwardSoftmaxRun n M s).val.mem "vsoftmax" j.val=Cell.mk .real (oldForwardSoftmaxRaw n M s j) := by
  simp only [oldForwardSoftmaxRun]
  rw [dense_at n "vsoftmax" _ _ j.val j.isLt]
  simp [oldForwardSoftmaxRaw,oldForwardSoftmaxRows,oldForwardSoftmaxTileAddress,oldForwardSoftmaxQueryAddress,loads,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv]
  all_goals rfl

theorem oldForwardSoftmax_frame (n : Nat) (M : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vsoftmax") (n ≤ i)) :
    (oldForwardSoftmaxRun n M s).val.mem r i=s.mem r i := by
  simp only [oldForwardSoftmaxRun]
  exact dense_frame n "vsoftmax" _ _ r i outside

#axiomsClean oldForwardSoftmax_safe
#axiomsClean oldForwardSoftmax_cell

end
end VeriTile.Triton.FP.BaddbmmMask
