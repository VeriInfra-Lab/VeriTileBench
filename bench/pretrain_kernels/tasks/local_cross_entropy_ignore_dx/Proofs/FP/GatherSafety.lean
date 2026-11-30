import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Gather

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 14500
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false

theorem safe_original_22 (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 262144≤bounds "vneg_4") (ht : 256≤bounds "vwhere_1") (hy : 256≤bounds "vgather_1")
    (s : State Carrier)
    (labels : ∀ i : Fin 256, 0≤(s.mem "vwhere_1" i.val).read .int ∧ (s.mem "vwhere_1" i.val).read .int<1024) :
    Safety.traceSafeList (model rest) bounds (originalStage22 256).surfaceBody s := by
  simp [originalStage22,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,indexed_supported,maxima]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    have path : i.val/2%128*2+i.val%2=i.val := row_index i
    simpa only [path] using i.isLt.trans_le ht
  · intro i
    have path : i.val/2%128*2+i.val%2=i.val := row_index i
    simp only [path]
    change gatherAddress i.val ((s.mem "vwhere_1" i.val).read .int)<bounds "vneg_4"
    exact (gather_bound i _ (labels i).1 (labels i).2).trans_le hx
  · intro i
    exact i.isLt.trans_le hy

theorem safe_original_26 (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 262144≤bounds "vscatter") (ht : 256≤bounds "vmax_1_index") (hy : 256≤bounds "vgather_2")
    (s : State Carrier)
    (labels : ∀ i : Fin 256, 0≤(s.mem "vmax_1_index" i.val).read .int ∧ (s.mem "vmax_1_index" i.val).read .int<1024) :
    Safety.traceSafeList (model rest) bounds (originalStage26 256).surfaceBody s := by
  simp [originalStage26,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,indexed_supported,maxima]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    have path : i.val/2%128*2+i.val%2=i.val := row_index i
    simpa only [path] using i.isLt.trans_le ht
  · intro i
    have path : i.val/2%128*2+i.val%2=i.val := row_index i
    simp only [path]
    change gatherAddress i.val ((s.mem "vmax_1_index" i.val).read .int)<bounds "vscatter"
    exact (gather_bound i _ (labels i).1 (labels i).2).trans_le hx
  · intro i
    exact i.isLt.trans_le hy

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
