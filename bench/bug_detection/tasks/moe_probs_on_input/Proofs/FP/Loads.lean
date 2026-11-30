import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Words

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.moe_probs_on_input
open VeriTile.Triton.FP.MoETopKRenorm (Axes Dispatch p32 emptyLoop tokenInput gateInput read_word)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6200000
set_option linter.unusedSimpArgs false

def weightAt (s : State Carrier) (token slot : Nat) : Carrier :=
  (s.mem "route_prob" (token*6+slot)).read .bf16

def weightedInput (M : Algebra Carrier) (s : State Carrier) (token slot : Nat) : Values Carrier .bf16 [1,2048] :=
  fun i=>M.cast none .bf16 .bf16 (M.binary p32 .bf16 .mul (weightAt s token slot) (tokenInput s.mem token i))

def picked (M : Algebra Carrier) (s : State Carrier) (token slot : Nat) : State Carrier :=
  let loop := s.setReg "slot" .nat [] (fun _=>slot)
  let expert := loop.setReg "expert" .nat [] (fun _=>slot)
  let weights := expert.setReg "weight" .bf16 [] (fun _=>weightAt s token slot)
  let loaded := weights.setReg "xin" .bf16 [1,2048] (tokenInput s.mem token)
  loaded.setReg "xin" .bf16 [1,2048] (weightedInput M s token slot)

theorem pick_run (M : Algebra Carrier) (s : State Carrier) (token slot : Nat) (ready : Dispatch s token slot) :
    run M pickCode (s.setReg "slot" .nat [] (fun _=>slot))=some (picked M s token slot) := by
  simp [pickCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,
    Broadcast.leftIndex,Broadcast.rightIndex,ComputeDType.eraseDType,TileShape.axisDim,
    ready.tokenIndex,ready.axes.hidden,ready.index,read_word,picked,weightAt,tokenInput,weightedInput,
    ofFloat,toFloat,Function.comp_apply] <;> rfl

def projectedInputs (s : State Carrier) (slot : Nat) : State Carrier :=
  (s.setReg "wg" .bf16 [2048,640] (gateInput s.mem "gate" slot)).setReg
    "wu" .bf16 [2048,640] (gateInput s.mem "up" slot)

theorem weights_run (M : Algebra Carrier) (s : State Carrier) (slot : Nat) (ready : Axes s)
    (selected : s.regs .nat [] "expert"=some (fun _=>slot)) :
    run M projectionInputCode s=some (projectedInputs s slot) := by
  simp [projectionInputCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,
    Broadcast.leftIndex,Broadcast.rightIndex,ComputeDType.eraseDType,TileShape.axisDim,
    ready.hidden,ready.intermediate,selected,projectedInputs,gateInput] <;> rfl

theorem picked_axes (M : Algebra Carrier) (s : State Carrier) (token slot : Nat) (ready : Dispatch s token slot) :
    Axes (picked M s token slot) := by
  constructor <;> simp [picked,State.setReg,ready.axes.tokens,ready.axes.hidden,ready.axes.experts,
    ready.axes.slots,ready.axes.intermediate]

theorem pick_safe (M : Algebra Carrier) (s : State Carrier) (token slot : Nat) (ready : Dispatch s token slot)
    (tokenInside : token<16) (slotInside : slot<6) (b : RegionName → Nat)
    (hi : 96≤b "route_index") (hp : 96≤b "route_prob") (hx : 32768≤b "x") :
    Safety.traceSafeList M b pickCode (s.setReg "slot" .nat [] (fun _=>slot)) := by
  simp [pickCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
    ComputeDType.eraseDType,TileShape.axisDim,ready.tokenIndex,ready.axes.hidden,ready.index,read_word]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | exact Nat.lt_of_lt_of_le (by omega) hi
    | exact Nat.lt_of_lt_of_le (by omega) hp
    | (intro i; have a := i.isLt; exact Nat.lt_of_lt_of_le (by omega) hx)
    | (intro i j; have a := i.isLt; have z := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hx)

theorem weights_safe (M : Algebra Carrier) (s : State Carrier) (slot : Nat) (slotInside : slot<6)
    (ready : Axes s) (selected : s.regs .nat [] "expert"=some (fun _=>slot))
    (b : RegionName → Nat) (hg : 167772160≤b "gate") (hu : 167772160≤b "up") :
    Safety.traceSafeList M b projectionInputCode s := by
  simp [projectionInputCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
    ComputeDType.eraseDType,TileShape.axisDim,ready.hidden,ready.intermediate,selected]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have a := i.isLt; have z := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hg)
    | (intro i j; have a := i.isLt; have z := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hu)

#axiomsClean pick_run
#axiomsClean weights_safe
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput
