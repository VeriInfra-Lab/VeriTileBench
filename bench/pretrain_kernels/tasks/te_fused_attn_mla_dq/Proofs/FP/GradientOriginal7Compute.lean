import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginal7Inputs
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


theorem gradientOriginal7_offset (group : Nat) (i : TileIndex [128,128]) :
    TiledDot.offset [128,128] group i=group*16384+i.1.val*128+i.2.1.val := by
  simp [TiledDot.offset,TileShape.product,TileShape.linearIndex,Nat.add_assoc]

theorem gradientOriginal7_offset_injective (group : Nat) :
    Function.Injective (fun i : TileIndex [128,128]=>group*16384+i.1.val*128+i.2.1.val) := by
  intro a b same
  apply TiledDot.offset_injective [128,128] group
  rw [gradientOriginal7_offset,gradientOriginal7_offset]
  exact same

def gradientOriginal7StoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def gradientOriginal7Publish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientOriginal7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M gradientOriginal7Compute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [gradientOriginal7Compute,gradientOriginal7Loop,gradientOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem gradientOriginal7_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientOriginal7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "vbmm_2") :
    Safety.traceSafeList M b gradientOriginal7Compute s := by
  have axes := ready.axes
  have group := ready.group
  simp [gradientOriginal7Compute,gradientOriginal7Loop,gradientOriginal7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  have slot := (TiledDot.offset_lt [128,128] cur 8 inRange (i,j,PUnit.unit)).trans_le size
  simpa only [gradientOriginal7_offset] using slot

theorem gradientOriginal7_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientOriginal7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (gradientOriginal7Publish M s cur ready x y a lx ly dot).val.mem "vbmm_2" (TiledDot.offset [128,128] cur i) =
      Cell.mk .bf16 (gradientOriginal7StoredWord M a i) := by
  simp only [gradientOriginal7Publish,gradientOriginal7_offset]
  apply State.scatter_readback
  exact gradientOriginal7_offset_injective cur

theorem gradientOriginal7_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientOriginal7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "vbmm_2") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (gradientOriginal7Publish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [gradientOriginal7Publish]
  simpa only [gradientOriginal7_offset] using TiledDot.write_frame [128,128] cur "vbmm_2" _ _ reg i outside

theorem gradientOriginal7_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientOriginal7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" (gradientOriginal7Publish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [gradientOriginal7Publish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean gradientOriginal7_publish_safe
#axiomsClean gradientOriginal7_publish_cell
#axiomsClean gradientOriginal7_publish_frame

end
end VeriTile.Triton.FP.TEMlaPair.Forward
