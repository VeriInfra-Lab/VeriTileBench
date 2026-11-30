import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardEndDotAddress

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


def newMlaForwardEndDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def newMlaForwardEndDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardEndDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r6_left"=some x)
    (ly : s.regs .bf16 [128,128] "r6_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M newMlaForwardEndDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaForwardEndDotCompute,newMlaForwardEndDotLoop,newMlaForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem newMlaForwardEndDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardEndDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r6_left"=some x)
    (ly : s.regs .bf16 [128,128] "r6_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "candidate_vbmm") :
    Safety.traceSafeList M b newMlaForwardEndDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [newMlaForwardEndDotCompute,newMlaForwardEndDotLoop,newMlaForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 8 inRange (i,j,PUnit.unit)).trans_le size

theorem newMlaForwardEndDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardEndDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r6_left"=some x)
    (ly : s.regs .bf16 [128,128] "r6_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (newMlaForwardEndDotPublish M s cur ready x y a lx ly dot).val.mem "candidate_vbmm" (dotOffset cur i) =
      Cell.mk .bf16 (newMlaForwardEndDotStoredWord M a i) := by
  simp only [newMlaForwardEndDotPublish]
  apply State.scatter_readback
  exact offset_injective cur

theorem newMlaForwardEndDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardEndDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r6_left"=some x)
    (ly : s.regs .bf16 [128,128] "r6_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbmm") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (newMlaForwardEndDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [newMlaForwardEndDotPublish]
  exact dot_write_frame cur "candidate_vbmm" _ _ reg i outside

theorem newMlaForwardEndDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardEndDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r6_left"=some x)
    (ly : s.regs .bf16 [128,128] "r6_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    DotAxes 128 "r6_row" "r6_col" "r6_lane" (newMlaForwardEndDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [newMlaForwardEndDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean newMlaForwardEndDot_publish_safe
#axiomsClean newMlaForwardEndDot_publish_cell
#axiomsClean newMlaForwardEndDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
