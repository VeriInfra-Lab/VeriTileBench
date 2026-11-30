import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.Original12Inputs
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


theorem queryOriginal12_offset (group : Nat) (i : TileIndex [128,192]) :
    TiledDot.offset [128,192] group i=group*24576+i.1.val*192+i.2.1.val := by
  simp [TiledDot.offset,TileShape.product,TileShape.linearIndex,Nat.add_assoc]

theorem queryOriginal12_offset_injective (group : Nat) :
    Function.Injective (fun i : TileIndex [128,192]=>group*24576+i.1.val*192+i.2.1.val) := by
  intro a b same
  apply TiledDot.offset_injective [128,192] group
  rw [queryOriginal12_offset,queryOriginal12_offset]
  exact same

def queryOriginal12StoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,192])
    (j : TileIndex [128,192]) : Carrier := M.cast none .fp32 .bf16 (a j)

def queryOriginal12Publish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : QueryOriginal12Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M queryOriginal12Compute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [queryOriginal12Compute,queryOriginal12Loop,queryOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem queryOriginal12_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : QueryOriginal12Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 196608≤b "vbmm_3") :
    Safety.traceSafeList M b queryOriginal12Compute s := by
  have axes := ready.axes
  have group := ready.group
  simp [queryOriginal12Compute,queryOriginal12Loop,queryOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  have slot := (TiledDot.offset_lt [128,192] cur 8 inRange (i,j,PUnit.unit)).trans_le size
  simpa only [queryOriginal12_offset] using slot

theorem queryOriginal12_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : QueryOriginal12Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,192]) :
    (queryOriginal12Publish M s cur ready x y a lx ly dot).val.mem "vbmm_3" (TiledDot.offset [128,192] cur i) =
      Cell.mk .bf16 (queryOriginal12StoredWord M a i) := by
  simp only [queryOriginal12Publish,queryOriginal12_offset]
  apply State.scatter_readback
  exact queryOriginal12_offset_injective cur

theorem queryOriginal12_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : QueryOriginal12Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "vbmm_3") (Or (i < cur*24576) ((cur+1)*24576 ≤ i))) :
    (queryOriginal12Publish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [queryOriginal12Publish]
  simpa only [queryOriginal12_offset] using TiledDot.write_frame [128,192] cur "vbmm_3" _ _ reg i outside

theorem queryOriginal12_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : QueryOriginal12Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,192])
    (a : Values Carrier .real [128,192])
    (lx : s.regs .bf16 [128,128] "r12_left"=some x)
    (ly : s.regs .bf16 [128,192] "r12_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" (queryOriginal12Publish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [queryOriginal12Publish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean queryOriginal12_publish_safe
#axiomsClean queryOriginal12_publish_cell
#axiomsClean queryOriginal12_publish_frame

end
end VeriTile.Triton.FP.TEMlaPair.Forward
