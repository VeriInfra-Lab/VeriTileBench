import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Source
import bench.bug_detection.tasks.ben_layernorm_welford.Proofs.FP.Words
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.LayerNormWelford
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def originalExecution (M : Algebra Carrier) (rows : Nat) (s : State Carrier) :
    {t : State Carrier // run M (originalRows rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalRows,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv] <;> rfl

theorem original_safe (M : Algebra Carrier) (rows : Nat) (bounds : RegionName → Nat)
    (hx : rows*2048≤bounds "x") (hw : 2048≤bounds "weight") (hb : 2048≤bounds "bias")
    (hy : rows*2048≤bounds "out") (s : State Carrier) :
    Safety.traceSafeList M bounds (originalRows rows).surfaceBody s := by
  simp [originalRows,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    integralMod,integralFloorDiv]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro row col tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hx; change row.val*2048+col.val<rows*2048; have r := row.isLt; have c := col.isLt; omega)
    | (intro row col tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hy; change row.val*2048+col.val<rows*2048; have r := row.isLt; have c := col.isLt; omega)
    | (intro j; exact j.isLt.trans_le hw)
    | (intro j; exact j.isLt.trans_le hb)
    | (intro j tail; cases tail; exact j.isLt.trans_le hw)
    | (intro j tail; cases tail; exact j.isLt.trans_le hb)
    | (intro row col tail; cases tail; exact col.isLt.trans_le hw)
    | (intro row col tail; cases tail; exact col.isLt.trans_le hb)
    | (intro row col; exact col.isLt.trans_le hw)
    | (intro row col; exact col.isLt.trans_le hb)
    | (intro row col; refine Nat.lt_of_lt_of_le ?_ hx; change row.val*2048+col.val<rows*2048; have r := row.isLt; have c := col.isLt; omega)
    | (intro row col; refine Nat.lt_of_lt_of_le ?_ hy; change row.val*2048+col.val<rows*2048; have r := row.isLt; have c := col.isLt; omega)
    | trace_state

end
end VeriTile.Triton.FP.LayerNormWelford
