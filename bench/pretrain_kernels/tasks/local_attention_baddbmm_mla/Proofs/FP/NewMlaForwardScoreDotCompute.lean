import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardScoreDotAddress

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


def newMlaForwardScoreDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (M.binary none .fp32 .mul (a j) (M.literal none .fp32 0.07216878364870322))

def newMlaForwardScoreDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r0_left"=some x)
    (ly : s.regs .bf16 [192,128] "r0_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M newMlaForwardScoreDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaForwardScoreDotCompute,newMlaForwardScoreDotLoop,newMlaForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem newMlaForwardScoreDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r0_left"=some x)
    (ly : s.regs .bf16 [192,128] "r0_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "candidate_vbaddbmm") :
    Safety.traceSafeList M b newMlaForwardScoreDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [newMlaForwardScoreDotCompute,newMlaForwardScoreDotLoop,newMlaForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 8 inRange (i,j,PUnit.unit)).trans_le size

theorem newMlaForwardScoreDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r0_left"=some x)
    (ly : s.regs .bf16 [192,128] "r0_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (newMlaForwardScoreDotPublish M s cur ready x y a lx ly dot).val.mem "candidate_vbaddbmm" (dotOffset cur i) =
      Cell.mk .bf16 (newMlaForwardScoreDotStoredWord M a i) := by
  simp only [newMlaForwardScoreDotPublish]
  apply State.scatter_readback
  exact offset_injective cur

theorem newMlaForwardScoreDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r0_left"=some x)
    (ly : s.regs .bf16 [192,128] "r0_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbaddbmm") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (newMlaForwardScoreDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [newMlaForwardScoreDotPublish]
  exact dot_write_frame cur "candidate_vbaddbmm" _ _ reg i outside

theorem newMlaForwardScoreDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaForwardScoreDotReady s cur)
    (x : Values Carrier .bf16 [128,192]) (y : Values Carrier .bf16 [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,192] "r0_left"=some x)
    (ly : s.regs .bf16 [192,128] "r0_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    DotAxes 192 "r0_row" "r0_col" "r0_lane" (newMlaForwardScoreDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [newMlaForwardScoreDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean newMlaForwardScoreDot_publish_safe
#axiomsClean newMlaForwardScoreDot_publish_cell
#axiomsClean newMlaForwardScoreDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
