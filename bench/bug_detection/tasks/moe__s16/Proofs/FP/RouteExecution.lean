import bench.bug_detection.tasks.moe__s16.Proofs.FP.Choice
import bench.support.FP.SiluExpansion
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option pp.maxSteps 6000

def routeStep (tokens : Nat) (rest : Algebra Carrier) (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) :
    {t : State Carrier // run (profile rest) (routingCode tokens) (s.setReg "slot" .nat [] (fun _=>slot))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [routingCode,routingStmt,emptyLoop,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    ready.axes.tokensAxis,ready.axes.experts,ready.lanes,exact_indexed tokens rest (some .fp32) slot inside,exact_maximum tokens rest (some .fp32) slot inside]
  erw [exact_indexed tokens rest (some .fp32) slot inside]
  simp [Option.map,State.setReg,ready.lanes,ready.axes.tokensAxis,ready.axes.experts,
    exact_maximum tokens rest (some .fp32) slot inside,store,State.scatter_regs,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  erw [exact_maximum tokens rest (some .fp32) slot inside]

theorem route_safe (tokens : Nat) (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hi : tokens*6≤bounds "route_index") (hp : tokens*6≤bounds "route_score") (slot : Nat) (inside : slot<6)
    (s : State Carrier) (ready : RoutingRegisters tokens s (remainingWords tokens slot)) :
    Safety.traceSafeList (profile rest) bounds (routingCode tokens) (s.setReg "slot" .nat [] (fun _=>slot)) := by
  simp [routingCode,routingStmt,emptyLoop,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,
    Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    ready.axes.tokensAxis,ready.axes.experts,ready.lanes,exact_indexed tokens rest (some .fp32) slot inside,exact_maximum tokens rest (some .fp32) slot inside]
  all_goals try erw [exact_indexed tokens rest (some .fp32) slot inside]
  all_goals try simp [Option.map,State.setReg,ready.lanes,ready.axes.tokensAxis,ready.axes.experts,
    exact_maximum tokens rest (some .fp32) slot inside,store,State.scatter_regs,bop,Broadcast.leftIndex,Broadcast.rightIndex,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,numeric,natLt,natLe,numericEq]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; have bound := i.isLt; exact Nat.lt_of_lt_of_le (by omega) hi)
    | (intro i; have bound := i.isLt; exact Nat.lt_of_lt_of_le (by omega) hp)

#axiomsClean route_safe
end
end VeriTile.Triton.FP.MoEPacked
