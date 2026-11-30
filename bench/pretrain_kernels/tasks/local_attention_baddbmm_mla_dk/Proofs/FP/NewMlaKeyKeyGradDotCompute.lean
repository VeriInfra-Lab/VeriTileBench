import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyKeyGradDotInputs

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


theorem newMlaKeyKeyGradDot_offset (group : Nat) (i : TileIndex [192,128]) :
    TiledDot.offset [192,128] group i=group*24576+i.1.val*128+i.2.1.val := by
  simp [TiledDot.offset,TileShape.product,TileShape.linearIndex,Nat.add_assoc]

theorem newMlaKeyKeyGradDot_offset_injective (group : Nat) :
    Function.Injective (fun i : TileIndex [192,128]=>group*24576+i.1.val*128+i.2.1.val) := by
  intro a b h
  apply TiledDot.offset_injective [192,128] group
  rw [newMlaKeyKeyGradDot_offset,newMlaKeyKeyGradDot_offset]
  exact h

def newMlaKeyKeyGradDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [192,128])
    (j : TileIndex [192,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def newMlaKeyKeyGradDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaKeyKeyGradDotReady s cur)
    (x : Values Carrier .bf16 [192,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [192,128])
    (lx : s.regs .bf16 [192,128] "r10_left"=some x)
    (ly : s.regs .bf16 [128,128] "r10_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M newMlaKeyKeyGradDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyKeyGradDotCompute,newMlaKeyKeyGradDotLoop,newMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem newMlaKeyKeyGradDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaKeyKeyGradDotReady s cur)
    (x : Values Carrier .bf16 [192,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [192,128])
    (lx : s.regs .bf16 [192,128] "r10_left"=some x)
    (ly : s.regs .bf16 [128,128] "r10_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 196608≤b "candidate_vbmm_2") :
    Safety.traceSafeList M b newMlaKeyKeyGradDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [newMlaKeyKeyGradDotCompute,newMlaKeyKeyGradDotLoop,newMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  have slot := (TiledDot.offset_lt [192,128] cur 8 inRange (i,j,PUnit.unit)).trans_le size
  simpa only [newMlaKeyKeyGradDot_offset] using slot

theorem newMlaKeyKeyGradDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaKeyKeyGradDotReady s cur)
    (x : Values Carrier .bf16 [192,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [192,128])
    (lx : s.regs .bf16 [192,128] "r10_left"=some x)
    (ly : s.regs .bf16 [128,128] "r10_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [192,128]) :
    (newMlaKeyKeyGradDotPublish M s cur ready x y a lx ly dot).val.mem "candidate_vbmm_2" (TiledDot.offset [192,128] cur i) =
      Cell.mk .bf16 (newMlaKeyKeyGradDotStoredWord M a i) := by
  simp only [newMlaKeyKeyGradDotPublish,newMlaKeyKeyGradDot_offset]
  apply State.scatter_readback
  exact newMlaKeyKeyGradDot_offset_injective cur

theorem newMlaKeyKeyGradDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaKeyKeyGradDotReady s cur)
    (x : Values Carrier .bf16 [192,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [192,128])
    (lx : s.regs .bf16 [192,128] "r10_left"=some x)
    (ly : s.regs .bf16 [128,128] "r10_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbmm_2") (Or (i < cur*24576) ((cur+1)*24576 ≤ i))) :
    (newMlaKeyKeyGradDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [newMlaKeyKeyGradDotPublish]
  simpa only [newMlaKeyKeyGradDot_offset] using TiledDot.write_frame [192,128] cur "candidate_vbmm_2" _ _ reg i outside

theorem newMlaKeyKeyGradDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewMlaKeyKeyGradDotReady s cur)
    (x : Values Carrier .bf16 [192,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [192,128])
    (lx : s.regs .bf16 [192,128] "r10_left"=some x)
    (ly : s.regs .bf16 [128,128] "r10_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    TiledDot.Axes 192 128 128 "r10_row" "r10_col" "r10_lane" (newMlaKeyKeyGradDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [newMlaKeyKeyGradDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean newMlaKeyKeyGradDot_publish_safe
#axiomsClean newMlaKeyKeyGradDot_publish_cell
#axiomsClean newMlaKeyKeyGradDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
