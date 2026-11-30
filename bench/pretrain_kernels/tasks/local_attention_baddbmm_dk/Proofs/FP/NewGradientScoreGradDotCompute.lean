import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientScoreGradDotInputs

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


def newGradientScoreGradDotStoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def newGradientScoreGradDotPublish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewGradientScoreGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r5_left"=some x)
    (ly : s.regs .bf16 [128,128] "r5_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M newGradientScoreGradDotCompute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [newGradientScoreGradDotCompute,newGradientScoreGradDotLoop,newGradientScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem newGradientScoreGradDot_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewGradientScoreGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r5_left"=some x)
    (ly : s.regs .bf16 [128,128] "r5_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<32) (size : 524288≤b "candidate_vbmm_1") :
    Safety.traceSafeList M b newGradientScoreGradDotCompute s := by
  have axes := ready.axes
  have group := ready.group
  simp [newGradientScoreGradDotCompute,newGradientScoreGradDotLoop,newGradientScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 32 inRange (i,j,PUnit.unit)).trans_le size

theorem newGradientScoreGradDot_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewGradientScoreGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r5_left"=some x)
    (ly : s.regs .bf16 [128,128] "r5_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (newGradientScoreGradDotPublish M s cur ready x y a lx ly dot).val.mem "candidate_vbmm_1" (dotOffset cur i) =
      Cell.mk .bf16 (newGradientScoreGradDotStoredWord M a i) := by
  simp only [newGradientScoreGradDotPublish]
  apply State.scatter_readback
  exact offset_injective cur

theorem newGradientScoreGradDot_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewGradientScoreGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r5_left"=some x)
    (ly : s.regs .bf16 [128,128] "r5_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbmm_1") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (newGradientScoreGradDotPublish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [newGradientScoreGradDotPublish]
  exact dot_write_frame cur "candidate_vbmm_1" _ _ reg i outside

theorem newGradientScoreGradDot_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : NewGradientScoreGradDotReady s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r5_left"=some x)
    (ly : s.regs .bf16 [128,128] "r5_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    DotAxes 128 "r5_row" "r5_col" "r5_lane" (newGradientScoreGradDotPublish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [newGradientScoreGradDotPublish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean newGradientScoreGradDot_publish_safe
#axiomsClean newGradientScoreGradDot_publish_cell
#axiomsClean newGradientScoreGradDot_publish_frame

end
end VeriTile.Triton.FP.BaddbmmMask
