import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScoreDotAddress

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


def oldMlaForwardScoreDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def oldMlaForwardScoreDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r2_left"=some x)
    (ly : s.regs .bf16 [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M oldMlaForwardScoreDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardScoreDotCompute,oldMlaForwardScoreDotLoop,oldMlaForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem oldMlaForwardScoreDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r2_left"=some x)
    (ly : s.regs .bf16 [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "vbmm") :
    Safety.traceSafeList M b oldMlaForwardScoreDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [oldMlaForwardScoreDotCompute,oldMlaForwardScoreDotLoop,oldMlaForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 8 inRange (i,j,PUnit.unit)).trans_le size

theorem oldMlaForwardScoreDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r2_left"=some x)
    (ly : s.regs .bf16 [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (oldMlaForwardScoreDotPublish M s cur ready x y a lx ly dot).val.mem "vbmm" (dotOffset cur i) =
      Cell.mk .bf16 (oldMlaForwardScoreDotStoredWord M a i) := by
  simp only [oldMlaForwardScoreDotPublish]
  apply State.scatter_readback
  exact offset_injective cur

theorem oldMlaForwardScoreDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r2_left"=some x)
    (ly : s.regs .bf16 [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "vbmm") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (oldMlaForwardScoreDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [oldMlaForwardScoreDotPublish]
  exact dot_write_frame cur "vbmm" _ _ reg i outside

theorem oldMlaForwardScoreDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r2_left"=some x)
    (ly : s.regs .bf16 [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    DotAxes 192 "r2_row" "r2_col" "r2_lane" (oldMlaForwardScoreDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [oldMlaForwardScoreDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean oldMlaForwardScoreDot_publish_safe
#axiomsClean oldMlaForwardScoreDot_publish_cell
#axiomsClean oldMlaForwardScoreDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
