import bench.bug_detection.tasks.moe__s16.Proofs.FP.Activation
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic (DotOracle DotSupport)
open VeriTile.Triton.FP.MoETopKRenorm (p32 matrixScatter matrixScatter_frame matrixScatter_at read_word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def downMatrix (mem : RegionName→Nat→Cell Carrier) (expert : Nat) :
    Values Carrier .bf16 [640,2048] :=
  fun i=>(mem "down" (expert*1310720+i.2.1.val*640+i.1.val)).read .bf16

def downContribution (M : Algebra Carrier) (dot : DotOracle) (packed : Bool) (tokens expert : Nat)
    (act : Values Carrier .bf16 [tokens,640]) (w : Values Carrier .real [tokens,1])
    (s : State Carrier) : Values Carrier .bf16 [tokens,2048] :=
  let got := castDot M dot act (downMatrix s.mem expert)
  if packed then got else weightedTile M tokens got w

def downState (M : Algebra Carrier) (dot : DotOracle) (packed : Bool) (tokens expert : Nat)
    (act : Values Carrier .bf16 [tokens,640]) (w : Values Carrier .real [tokens,1])
    (s : State Carrier) : State Carrier :=
  let wd := downMatrix s.mem expert
  let first := s.setReg "wd" .bf16 [640,2048] wd
  let got := castDot M dot act wd
  let second := first.setReg "y" .bf16 [tokens,2048] got
  if packed then second else second.setReg "y" .bf16 [tokens,2048] (weightedTile M tokens got w)

theorem down_trace (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (packed : Bool) (tokens expert : Nat) (s : State Carrier) (axes : Axes tokens s)
    (current : s.regs .nat [] "expert"=some (fun _=>expert)) (he : expert<128)
    (act : Values Carrier .bf16 [tokens,640]) (weight : Values Carrier .real [tokens,1])
    (ha : s.regs .bf16 [tokens,640] "act"=some act) (hw : s.regs .real [tokens,1] "weight"=some weight)
    (b : RegionName→Nat) (hd : 167772160≤b "down") :
    Trace M b (downProjectionCode packed tokens) s (downState M dot packed tokens expert act weight s) := by
  unfold DotSupport at supports
  constructor
  · cases packed <;>
      simp [downProjectionCode,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,candidateTemplate,
        ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,
        State.setReg,numeric,bop,ComputeDType.eraseDType,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
        axes.hidden,axes.intermediate,current,ha,hw,supports,downState,downMatrix,castDot,weightedTile,scaledLane,
        p32,ofFloat,toFloat,Function.comp_apply] <;> rfl
  · cases packed <;>
      simp [downProjectionCode,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,candidateTemplate,
        ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
        Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,
        evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,ComputeDType.eraseDType,
        Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,axes.hidden,axes.intermediate,current,ha,hw,supports]
    all_goals intro i j
    all_goals
      have ih := i.isLt
      have jh := j.isLt
      exact Nat.lt_of_lt_of_le (by omega) hd

theorem contribution_reg (M : Algebra Carrier) (dot : DotOracle) (packed : Bool)
    (tokens expert : Nat) (act : Values Carrier .bf16 [tokens,640]) (weight : Values Carrier .real [tokens,1])
    (s : State Carrier) :
    (downState M dot packed tokens expert act weight s).regs .bf16 [tokens,2048] "y" =
      some (downContribution M dot packed tokens expert act weight s) := by
  cases packed <;> simp [downState,downContribution]

def outputTile (tokens : Nat) (mem : RegionName→Nat→Cell Carrier) : Values Carrier .bf16 [tokens,2048] :=
  fun i=>(mem "out" (i.1.val*2048+i.2.1.val)).read .bf16

def addOutput (M : Algebra Carrier) (acc contribution : Carrier) :=
  M.cast none .bf16 .bf16 (M.binary p32 .bf16 .add acc contribution)

def writeOutput (M : Algebra Carrier) (tokens : Nat) (y : Values Carrier .bf16 [tokens,2048])
    (s : State Carrier) : State Carrier :=
  let old := outputTile tokens s.mem
  let initialized := s.setReg "out" .bf16 [tokens,2048] old
  matrixScatter "out" (fun i=>Cell.mk .bf16 (addOutput M (old i) (y i))) initialized

theorem output_trace (M : Algebra Carrier) (packed : Bool) (tokens : Nat)
    (s : State Carrier) (hidden : s.regs .nat [2048] "h"=some (fun i=>i.1.val))
    (rows : s.regs .nat [tokens] "tokens"=some (fun i=>i.1.val))
    (y : Values Carrier .bf16 [tokens,2048]) (current : s.regs .bf16 [tokens,2048] "y"=some y)
    (b : RegionName→Nat) (ho : tokens*2048≤b "out") :
    Trace M b (storeCode packed tokens) s (writeOutput M tokens y s) := by
  constructor
  · cases packed <;>
      simp [storeCode,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,candidateTemplate,
        ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,
        numeric,bop,ComputeDType.eraseDType,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,hidden,rows,current,
        writeOutput,outputTile,addOutput,matrixScatter,store,State.scatter_regs,p32,toFloat,ofFloat,Function.comp_apply] <;> rfl
  · cases packed <;>
      simp [storeCode,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,candidateTemplate,
        ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
        Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,
        evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,ComputeDType.eraseDType,
        Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,hidden,rows,current]
    all_goals constructor
    all_goals first
      | (intro i j; have ih := i.isLt; have jh := j.isLt; exact Nat.lt_of_lt_of_le (by omega) ho)
      | (split <;> trivial)

theorem output_frame (M : Algebra Carrier) (tokens : Nat) (y : Values Carrier .bf16 [tokens,2048])
    (s : State Carrier) (r : RegionName) (i : Nat) (different : r≠"out") :
    (writeOutput M tokens y s).mem r i=s.mem r i := by
  unfold writeOutput
  rw [matrixScatter_frame _ _ i different]
  rfl

theorem output_readback (M : Algebra Carrier) (tokens : Nat) (y : Values Carrier .bf16 [tokens,2048])
    (s : State Carrier) (row : Fin tokens) (col : Fin 2048) :
    (writeOutput M tokens y s).mem "out" (row.val*2048+col.val) =
      Cell.mk .bf16 (addOutput M (outputTile tokens s.mem (row,col,PUnit.unit)) (y (row,col,PUnit.unit))) := by
  unfold writeOutput
  rw [matrixScatter_at]

#axiomsClean down_trace
#axiomsClean output_trace
#axiomsClean output_readback
end
end VeriTile.Triton.FP.MoEPacked
