import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardScoreDotAddress

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def oldForwardScoreDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def oldForwardScoreDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r2_left"=some x)
    (ly : s.regs .bf16 [128,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M oldForwardScoreDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [oldForwardScoreDotCompute,oldForwardScoreDotLoop,oldForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem oldForwardScoreDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r2_left"=some x)
    (ly : s.regs .bf16 [128,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<32) (size : 524288≤b "vbmm") :
    Safety.traceSafeList M b oldForwardScoreDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [oldForwardScoreDotCompute,oldForwardScoreDotLoop,oldForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 32 inRange (i,j,PUnit.unit)).trans_le size

theorem oldForwardScoreDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r2_left"=some x)
    (ly : s.regs .bf16 [128,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (oldForwardScoreDotPublish M s cur ready x y a lx ly dot).val.mem "vbmm" (dotOffset cur i) =
      Cell.mk .bf16 (oldForwardScoreDotStoredWord M a i) := by
  simp only [oldForwardScoreDotPublish]
  apply State.scatter_readback
  exact offset_injective cur

theorem oldForwardScoreDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r2_left"=some x)
    (ly : s.regs .bf16 [128,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "vbmm") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (oldForwardScoreDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [oldForwardScoreDotPublish]
  exact dot_write_frame cur "vbmm" _ _ reg i outside

theorem oldForwardScoreDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r2_left"=some x)
    (ly : s.regs .bf16 [128,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    DotAxes 128 "r2_row" "r2_col" "r2_lane" (oldForwardScoreDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [oldForwardScoreDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean oldForwardScoreDot_publish_safe
#axiomsClean oldForwardScoreDot_publish_cell
#axiomsClean oldForwardScoreDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
