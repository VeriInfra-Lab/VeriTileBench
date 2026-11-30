import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryQueryGradDotInputs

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


def oldMlaQueryQueryGradDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,192])
    (j : TileIndex [128,192]) : Carrier := M.cast none .fp32 .bf16 (a j)

def oldMlaQueryQueryGradDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaQueryQueryGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M oldMlaQueryQueryGradDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaQueryQueryGradDotCompute,oldMlaQueryQueryGradDotLoop,oldMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem oldMlaQueryQueryGradDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaQueryQueryGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 196608≤b "vbmm_3") :
    Safety.traceSafeList M b oldMlaQueryQueryGradDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [oldMlaQueryQueryGradDotCompute,oldMlaQueryQueryGradDotLoop,oldMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  have offset := (TiledDot.offset_lt [128,192] cur 8 inRange (i,j,PUnit.unit)).trans_le size
  simpa only [mlaQueryDot_offset] using offset

theorem oldMlaQueryQueryGradDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaQueryQueryGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,192]) :
    (oldMlaQueryQueryGradDotPublish M s cur ready x y a lx ly dot).val.mem "vbmm_3" (TiledDot.offset [128,192] cur i) =
      Cell.mk .bf16 (oldMlaQueryQueryGradDotStoredWord M a i) := by
  simp only [oldMlaQueryQueryGradDotPublish,mlaQueryDot_offset]
  apply State.scatter_readback
  exact mlaQueryDot_offset_injective cur

theorem oldMlaQueryQueryGradDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaQueryQueryGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "vbmm_3") (Or (i < cur*24576) ((cur+1)*24576 ≤ i))) :
    (oldMlaQueryQueryGradDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [oldMlaQueryQueryGradDotPublish]
  simpa only [mlaQueryDot_offset] using TiledDot.write_frame [128,192] cur "vbmm_3" _ _ reg i outside

theorem oldMlaQueryQueryGradDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : OldMlaQueryQueryGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" (oldMlaQueryQueryGradDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [oldMlaQueryQueryGradDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean oldMlaQueryQueryGradDot_publish_safe
#axiomsClean oldMlaQueryQueryGradDot_publish_cell
#axiomsClean oldMlaQueryQueryGradDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
