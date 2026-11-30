import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Candidate2Address

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def candidate2StoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast (some .fp32) .real .real (a j)

def candidate2Publish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : Candidate2Ready s cur)
    (x : Values Carrier .real [128,192]) (y : Values Carrier .real [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .real [128,192] "r2_left"=some x)
    (ly : s.regs .real [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dot p (batch:=[]) x y=some a) :
    {t : State Carrier // run M candidate2Compute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [candidate2Compute,candidate2Loop,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem candidate2_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : Candidate2Ready s cur)
    (x : Values Carrier .real [128,192]) (y : Values Carrier .real [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .real [128,192] "r2_left"=some x)
    (ly : s.regs .real [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dot p (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "candidate_vbmm") :
    Safety.traceSafeList M b candidate2Compute s := by
  have axes := ready.axes
  have group := ready.group
  simp [candidate2Compute,candidate2Loop,candidate2,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 8 inRange (i,j,PUnit.unit)).trans_le size

theorem candidate2_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : Candidate2Ready s cur)
    (x : Values Carrier .real [128,192]) (y : Values Carrier .real [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .real [128,192] "r2_left"=some x)
    (ly : s.regs .real [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dot p (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (candidate2Publish M s cur ready x y a lx ly dot).val.mem "candidate_vbmm" (dotOffset cur i) =
      Cell.mk .real (candidate2StoredWord M a i) := by
  simp only [candidate2Publish]
  apply State.scatter_readback
  exact offset_injective cur

theorem candidate2_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : Candidate2Ready s cur)
    (x : Values Carrier .real [128,192]) (y : Values Carrier .real [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .real [128,192] "r2_left"=some x)
    (ly : s.regs .real [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dot p (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbmm") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (candidate2Publish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [candidate2Publish]
  exact dot_write_frame cur "candidate_vbmm" _ _ reg i outside

theorem candidate2_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : Candidate2Ready s cur)
    (x : Values Carrier .real [128,192]) (y : Values Carrier .real [192,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .real [128,192] "r2_left"=some x)
    (ly : s.regs .real [192,128] "r2_right"=some y)
    (dot : ∀ p, M.dot p (batch:=[]) x y=some a) :
    DotAxes 192 "r2_row" "r2_col" "r2_lane" (candidate2Publish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [candidate2Publish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean candidate2_publish_safe
#axiomsClean candidate2_publish_cell
#axiomsClean candidate2_publish_frame

end
end VeriTile.Triton.FP.TEMlaPair.Forward
