import bench.bug_detection.tasks.moe__s16.Proofs.FP.GateLoads
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic (DotOracle DotSupport)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.reshapeIndex

theorem packed_sizes (tokens : Nat) :
    TileShape.product [tokens,1280]=TileShape.product [tokens,2,640] := rfl

def transposedProjection (tokens : Nat) (raw : Values Carrier .bf16 [tokens,1280]) :
    Values Carrier .bf16 [tokens,640,2] :=
  transposeValues [tokens] (fun i=>raw (TileShape.reshapeIndex (packed_sizes tokens) i))

def choosePart (tokens : Nat) (p : Fin 2) (raw : Values Carrier .bf16 [tokens,1280]) :
    Values Carrier .bf16 [tokens,640] :=
  fun i => (transposedProjection tokens raw) (TileShape.appendAxisIndex [tokens,640] i p)

def splitGates (M : Algebra Carrier) (dot : DotOracle) (tokens : Nat)
    (x : Values Carrier .bf16 [tokens,2048]) (weights : Values Carrier .bf16 [2048,1280])
    (s : State Carrier) : State Carrier :=
  let words := castDot M dot x weights
  let first := s.setReg "gu" .bf16 [tokens,1280] words
  let second := first.setReg "gu" .bf16 [tokens,640,2] (transposedProjection tokens words)
  let withG := second.setReg "g" .bf16 [tokens,640] (choosePart tokens 0 words)
  withG.setReg "u" .bf16 [tokens,640] (choosePart tokens 1 words)

theorem split_gate_run (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (x : Values Carrier .bf16 [tokens,2048]) (weights : Values Carrier .bf16 [2048,1280])
    (s : State Carrier) (xReg : s.regs .bf16 [tokens,2048] "xin"=some x)
    (wReg : s.regs .bf16 [2048,1280] "wp"=some weights) :
    run M (gateDotAndSplit tokens) s=some (splitGates M dot tokens x weights s) := by
  unfold DotSupport at supports
  simp [gateDotAndSplit,projectionTail,projectionCode,branchBody,expertBody,candidateTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,
    ofFloat,toFloat,castDot,splitGates,transposedProjection,choosePart,xReg,wReg,supports,
    if_pos (packed_sizes tokens),Function.comp_apply]
  rfl

theorem split_gate_safe (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (x : Values Carrier .bf16 [tokens,2048]) (weights : Values Carrier .bf16 [2048,1280])
    (s : State Carrier) (xReg : s.regs .bf16 [tokens,2048] "xin"=some x)
    (wReg : s.regs .bf16 [2048,1280] "wp"=some weights) (b : RegionName→Nat) :
    Safety.traceSafeList M b (gateDotAndSplit tokens) s := by
  unfold DotSupport at supports
  simp [gateDotAndSplit,projectionTail,projectionCode,branchBody,expertBody,candidateTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,
    ofFloat,toFloat,xReg,wReg,supports,if_pos (packed_sizes tokens),Function.comp_apply]

theorem selected_gate_word (tokens : Nat) (part : Fin 2)
    (raw : Values Carrier .bf16 [tokens,1280]) (row : Fin tokens) (col : Fin 640) :
    choosePart tokens part raw (row,col,PUnit.unit) = raw (row,packedColumn part col,PUnit.unit) :=
  split_after_transpose tokens (packed_sizes tokens) raw row col part

#axiomsClean split_gate_run
#axiomsClean split_gate_safe
#axiomsClean selected_gate_word
end
end VeriTile.Triton.FP.MoEPacked
