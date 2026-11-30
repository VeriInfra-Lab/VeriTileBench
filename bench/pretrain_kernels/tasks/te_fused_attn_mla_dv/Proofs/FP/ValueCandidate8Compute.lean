import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ValueCandidate8Address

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


def valueCandidate8StoredWord (M : Algebra Carrier) (a : Values Carrier .real [128,128])
    (j : TileIndex [128,128]) : Carrier := M.cast none .fp32 .bf16 (a j)

def valueCandidate8Publish (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : ValueCandidate8Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r8_left"=some x)
    (ly : s.regs .bf16 [128,128] "r8_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    {t : State Carrier // run M valueCandidate8Compute s=some t} := by
  have axes := ready.axes
  have group := ready.group
  refine ⟨?_,?_⟩
  swap
  simp [valueCandidate8Compute,valueCandidate8Loop,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  rfl

theorem valueCandidate8_publish_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : ValueCandidate8Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r8_left"=some x)
    (ly : s.regs .bf16 [128,128] "r8_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (b : RegionName→Nat) (inRange : cur<8) (size : 131072≤b "candidate_vbmm_2") :
    Safety.traceSafeList M b valueCandidate8Compute s := by
  have axes := ready.axes
  have group := ready.group
  simp [valueCandidate8Compute,valueCandidate8Loop,Value.candidate8,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group,lx,ly,dot]
  intro i j
  exact (dot_offset_lt cur 8 inRange (i,j,PUnit.unit)).trans_le size

theorem valueCandidate8_publish_cell (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : ValueCandidate8Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r8_left"=some x)
    (ly : s.regs .bf16 [128,128] "r8_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (i : TileIndex [128,128]) :
    (valueCandidate8Publish M s cur ready x y a lx ly dot).val.mem "candidate_vbmm_2" (dotOffset cur i) =
      Cell.mk .bf16 (valueCandidate8StoredWord M a i) := by
  simp only [valueCandidate8Publish]
  apply State.scatter_readback
  exact offset_injective cur

theorem valueCandidate8_publish_frame (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : ValueCandidate8Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r8_left"=some x)
    (ly : s.regs .bf16 [128,128] "r8_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a)
    (reg : RegionName) (i : Nat)
    (outside : Or (reg ≠ "candidate_vbmm_2") (Or (i < cur*16384) ((cur+1)*16384 ≤ i))) :
    (valueCandidate8Publish M s cur ready x y a lx ly dot).val.mem reg i=s.mem reg i := by
  simp only [valueCandidate8Publish]
  exact dot_write_frame cur "candidate_vbmm_2" _ _ reg i outside

theorem valueCandidate8_publish_axes (M : Algebra Carrier) (s : State Carrier) (cur : Nat)
    (ready : ValueCandidate8Ready s cur)
    (x : Values Carrier .bf16 [128,128]) (y : Values Carrier .bf16 [128,128])
    (a : Values Carrier .real [128,128])
    (lx : s.regs .bf16 [128,128] "r8_left"=some x)
    (ly : s.regs .bf16 [128,128] "r8_right"=some y)
    (dot : ∀ p, M.dotTyped p .bf16 .bf16 .fp32 {} (batch:=[]) x y=some a) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (valueCandidate8Publish M s cur ready x y a lx ly dot).val := by
  have axes := ready.axes
  constructor <;> simp [valueCandidate8Publish,State.scatter_regs,State.setReg,axes.row,axes.col,axes.lane]

#axiomsClean valueCandidate8_publish_safe
#axiomsClean valueCandidate8_publish_cell
#axiomsClean valueCandidate8_publish_frame

end
end VeriTile.Triton.FP.TEMlaPair.Forward
