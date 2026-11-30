import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCandidate7Inputs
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


theorem gradientCandidate7_offset (group : Nat) (i : TileIndex [128,128]) :
    TiledDot.offset [128,128] group i=group*16384+i.1.val*128+i.2.1.val := by
  simp [TiledDot.offset,TileShape.product,TileShape.linearIndex,Nat.add_assoc]

theorem gradientCandidate7_offset_injective (group : Nat) :
    Function.Injective (fun i : TileIndex [128,128]=>group*16384+i.1.val*128+i.2.1.val) := by
  intro a b same
  apply TiledDot.offset_injective [128,128] group
  rw [gradientCandidate7_offset,gradientCandidate7_offset]
  exact same

def gradientCandidate7StoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def gradientCandidate7Publish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientCandidate7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M gradientCandidate7Compute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [gradientCandidate7Compute,gradientCandidate7Loop,gradientCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem gradientCandidate7_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientCandidate7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "candidate_vbmm_2") :
    Safety.traceSafeList M b gradientCandidate7Compute s := by
  have axes := ready.axes
  have group := ready.group
  simp [gradientCandidate7Compute,gradientCandidate7Loop,gradientCandidate7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  have slot := (TiledDot.offset_lt [128,128] cur 8 inRange (i,j,PUnit.unit)).trans_le size
  simpa only [gradientCandidate7_offset] using slot

theorem gradientCandidate7_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientCandidate7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (gradientCandidate7Publish M s cur ready x y a lx ly dot).val.mem "candidate_vbmm_2" (TiledDot.offset [128,128] cur i) =
      Cell.mk .bf16 (gradientCandidate7StoredWord M a i) := by
  simp only [gradientCandidate7Publish,gradientCandidate7_offset]
  apply State.scatter_readback
  exact gradientCandidate7_offset_injective cur

theorem gradientCandidate7_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientCandidate7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbmm_2") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (gradientCandidate7Publish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [gradientCandidate7Publish]
  simpa only [gradientCandidate7_offset] using TiledDot.write_frame [128,128] cur "candidate_vbmm_2" _ _ reg i outside

theorem gradientCandidate7_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : GradientCandidate7Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r7_left"=some x)
    (ly : s.regs .bf16 [128,128] "r7_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" (gradientCandidate7Publish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [gradientCandidate7Publish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean gradientCandidate7_publish_safe
#axiomsClean gradientCandidate7_publish_cell
#axiomsClean gradientCandidate7_publish_frame

end
end VeriTile.Triton.FP.TEMlaPair.Forward
