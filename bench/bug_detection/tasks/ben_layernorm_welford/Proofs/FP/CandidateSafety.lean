import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Candidate

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

theorem prefix_safe (rest : Algebra Carrier) (rows : Nat) (bounds : RegionName → Nat)
    (hx : rows*2048≤bounds "x") (hw : 2048≤bounds "weight") (s : State Carrier)  :
    Safety.traceSafeList (model rest) bounds (candidatePrefix rows) s := by
  simp [candidatePrefix,candidateRows,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro r j; refine Nat.lt_of_lt_of_le ?_ hx; change r.val*2048+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro r j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hx; change r.val*2048+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro j; exact j.isLt.trans_le hw)
    | (intro j tail; cases tail; exact j.isLt.trans_le hw)
    | (intro r j; exact j.isLt.trans_le hw)
    | (intro r j tail; cases tail; exact j.isLt.trans_le hw)
    | trace_state

theorem iteration_safe (rest : Algebra Carrier) (rows : Nat) (bounds : RegionName → Nat)
    (hx : rows*2048≤bounds "x") (chunk count : Nat) (below : chunk<8) (s : State Carrier) (fixed : SampleRegisters rows count s) :
    Safety.traceSafeList (model rest) bounds (candidateIteration rows) (s.setReg "chunk" .nat [] (fun _=>chunk)) := by
  simp [candidateIteration,candidateRows,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,fixed.row,fixed.chunkColumn,fixed.countValue,fixed.mean,fixed.squaredDeviation]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro r j; refine Nat.lt_of_lt_of_le ?_ hx; change r.val*2048+chunk*256+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro r j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hx; change r.val*2048+chunk*256+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | trace_state

theorem suffix_safe (rest : Algebra Carrier) (rows : Nat) (bounds : RegionName → Nat)
    (hx : rows*2048≤bounds "x") (count : Nat) (hb : 2048≤bounds "bias") (hy : rows*2048≤bounds "out") (s : State Carrier) (fixed : SampleRegisters rows count s) :
    Safety.traceSafeList (model rest) bounds (candidateSuffix rows) s := by
  simp [candidateSuffix,candidateRows,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv,fixed.row,fixed.column,fixed.weight,fixed.countValue,fixed.mean,fixed.squaredDeviation]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro r j; refine Nat.lt_of_lt_of_le ?_ hx; change r.val*2048+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro r j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hx; change r.val*2048+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro r j; refine Nat.lt_of_lt_of_le ?_ hy; change r.val*2048+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro r j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hy; change r.val*2048+j.val<rows*2048; have h₁ := r.isLt; have h₂ := j.isLt; omega)
    | (intro j; exact j.isLt.trans_le hb)
    | (intro j tail; cases tail; exact j.isLt.trans_le hb)
    | (intro r j; exact j.isLt.trans_le hb)
    | (intro r j tail; cases tail; exact j.isLt.trans_le hb)
    | trace_state

end
end VeriTile.Triton.FP.LayerNormWelford
