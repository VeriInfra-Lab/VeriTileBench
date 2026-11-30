import bench.bug_detection.tasks.moe__s16.Proofs.FP.Inputs
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ProbabilityWords
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm
  (p32 profile matrixScatter matrixScatter_frame matrixScatter_at zero_literal)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def topValues (M : Algebra Carrier) (tokens : Nat) (mem : RegionName→Nat→Cell Carrier) :
    Values Carrier .real [tokens,6] :=
  fun i=>M.fp32Load ((mem "route_score" (i.1.val*6+i.2.1.val)).read .real)

def normalizeTop (M : Algebra Carrier) (tokens : Nat) (scores : Values Carrier .real [tokens,6]) :
    Values Carrier .real [tokens,6] :=
  let sums := M.reduceSum p32 (shape:=[tokens,6]) 1 Bool.true scores
  fun i=>M.binary p32 .real .div (scores i) (M.binary p32 .real .add
    (sums (i.1,0,PUnit.unit)) (M.literal p32 .real 0.00000000000000000001))

def scaledWeight (M : Algebra Carrier) (tokens : Nat) (scores : Values Carrier .real [tokens,6]) :
    Values Carrier .real [tokens,6] :=
  fun i=>M.binary p32 .real .mul (scores i) (M.literal p32 .real 2.826)

def allWeights (M : Algebra Carrier) (tokens : Nat) (mem : RegionName→Nat→Cell Carrier) :
    Values Carrier .real [tokens,6] :=
  scaledWeight M tokens (normalizeTop M tokens (topValues M tokens mem))

def zeroTile (M : Algebra Carrier) (tokens : Nat) : Values Carrier .bf16 [tokens,2048] :=
  fun _=>M.cast none .real .bf16 (M.literal none .real 0)

def weightRegs (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) : State Carrier :=
  let scores := topValues M tokens s.mem
  let loaded := s.setReg "top" .real [tokens,6] scores
  let normalized := normalizeTop M tokens scores
  let updated := loaded.setReg "top" .real [tokens,6] normalized
  updated.setReg "prob" .real [tokens,6] (scaledWeight M tokens normalized)

def probabilityState (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) : State Carrier :=
  matrixScatter "out" (fun i=>Cell.mk .bf16 (zeroTile M tokens i))
    (matrixScatter "route_prob" (fun i=>Cell.mk .real (allWeights M tokens s.mem i))
      (weightRegs M tokens s))

theorem probability_run (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) (ready : Axes tokens s) :
    run M (probabilityCode tokens) s=some (probabilityState M tokens s) := by
  simp [probabilityCode,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,Option.bind,numeric,natLt,natLe,numericEq,bop,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    State.scatter_regs,store,ready.tokensAxis,ready.hidden,ready.slots,probabilityState,weightRegs,matrixScatter,
    allWeights,topValues,normalizeTop,scaledWeight,zeroTile,toFloat,ofFloat,Function.comp_apply,TileShape.insertAxisIndex]
  rfl

theorem probability_safe (M : Algebra Carrier) (tokens : Nat) (bounds : RegionName→Nat)
    (hs : tokens*6≤bounds "route_score") (hp : tokens*6≤bounds "route_prob") (hy : tokens*2048≤bounds "out")
    (s : State Carrier) (ready : Axes tokens s) :
    Safety.traceSafeList M bounds (probabilityCode tokens) s := by
  simp [probabilityCode,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,Safety.traceSafeList,
    Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    ready.tokensAxis,ready.hidden,ready.slots]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hs)
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hp)
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hy)

theorem probability_memory (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) :
    (probabilityState M tokens s).mem =
      (matrixScatter "out" (fun i=>Cell.mk .bf16 (zeroTile M tokens i))
        (matrixScatter "route_prob" (fun i=>Cell.mk .real (allWeights M tokens s.mem i)) s)).mem := by
  simp only [probabilityState,matrixScatter,FP.SiluExpansion.scatter_memory,weightRegs,State.setReg_mem]

theorem probability_frame (M : Algebra Carrier) (tokens : Nat) (s : State Carrier)
    (r : RegionName) (i : Nat) (outsideOut : r≠"out") (outsideProb : r≠"route_prob") :
    (probabilityState M tokens s).mem r i=s.mem r i := by
  rw [probability_memory,matrixScatter_frame _ _ i outsideOut,matrixScatter_frame _ _ i outsideProb]

theorem probability_axes (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) (ready : Axes tokens s) :
    Axes tokens (probabilityState M tokens s) := by
  constructor <;> simp [probabilityState,weightRegs,matrixScatter,State.scatter_regs,State.setReg,
    ready.tokensAxis,ready.hidden,ready.experts,ready.slots,ready.intermediate]

#axiomsClean probability_run
#axiomsClean probability_safe
#axiomsClean probability_memory
end
end VeriTile.Triton.FP.MoEPacked
