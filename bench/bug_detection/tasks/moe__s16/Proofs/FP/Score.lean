import bench.bug_detection.tasks.moe__s16.Proofs.FP.Inputs
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (profile p32 half32 singleWord dot16_available sigmoid_zero)
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

def setupStage (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) :
    {t : State Carrier // run M (setupCode tokens) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [setupCode,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,Option.bind]
  rfl

theorem setup_axes (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) :
    Axes tokens (setupStage M tokens s).val := by
  constructor <;> simp [setupStage,State.setReg]

theorem setup_memory (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) :
    (setupStage M tokens s).val.mem=s.mem := rfl

theorem setup_safe (M : Algebra Carrier) (tokens : Nat) (bounds : RegionName → Nat) (s : State Carrier) :
    Safety.traceSafeList M bounds (setupCode tokens) s := by
  simp [setupCode,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeCompute,Safety.safeOp,Safety.safeExpr,Safety.safeAddress,Safety.safeMask,step,
    evalExpr,evalComputeOp,evalOp_unfold,State.setReg,Option.bind]
  all_goals simp [Safety.safeOp.eq_def,Safety.safeExpr,Safety.safeCompute,Safety.safeAddress,Safety.safeMask]

def scores (rest : Algebra Carrier) (tokens : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [tokens,128] :=
  let M := profile rest
  let product := dot16 rest (xValues tokens mem) (routerValues mem)
  fun i=>M.unary p32 .sigmoid (M.cast p32 .bf16 .real (M.cast none .fp32 .bf16 (product i)))

structure RoutingRegisters (tokens : Nat) (s : State Carrier)
    (remaining : Values Carrier .real [tokens,128]) : Prop where
  axes : Axes tokens s
  x : s.regs .bf16 [tokens,2048] "x"=some (xValues tokens s.mem)
  lanes : s.regs .real [tokens,128] "remaining"=some remaining

def scoreStage (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier) (ready : Axes tokens s) :
    {t : State Carrier // run (profile rest) (scoreCode tokens) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scoreCode,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,State.setReg,Option.bind,numeric,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,ready.tokensAxis,ready.hidden,ready.experts,dot16_available]
  rfl

theorem score_memory (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier) (ready : Axes tokens s) :
    (scoreStage rest tokens s ready).val.mem=s.mem := rfl

private theorem same_bf16 (rest : Algebra Carrier) (v : Carrier) :
    (profile rest).cast (some .fp32) .bf16 .bf16 v = v := rfl

attribute [local irreducible] profile dot16 in
theorem score_registers (rest : Algebra Carrier) (tokens : Nat) (s : State Carrier) (ready : Axes tokens s) :
    RoutingRegisters tokens (scoreStage rest tokens s ready).val (scores rest tokens s.mem) := by
  constructor
  · constructor <;> simp only [scoreStage,String.reduceEq,if_true,if_false,ready.tokensAxis,
      ready.hidden,ready.experts,ready.slots,ready.intermediate]
  · simp only [scoreStage,String.reduceEq,if_true,if_false,dif_pos rfl,dif_pos trivial,
      xValues,Broadcast.leftIndex,Broadcast.rightIndex]
    rfl
  · simp only [scoreStage,String.reduceEq,if_true,if_false,dif_pos rfl,dif_pos trivial,scores,xValues,routerValues,
      Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,same_bf16,Function.comp_def,p32,id_eq]
    rfl

theorem score_safe (rest : Algebra Carrier) (tokens : Nat) (bounds : RegionName → Nat)
    (hx : tokens*2048≤bounds "x") (hr : 262144≤bounds "router") (s : State Carrier) (ready : Axes tokens s) :
    Safety.traceSafeList (profile rest) bounds (scoreCode tokens) s := by
  simp [scoreCode,prefixCode,prefixTemplate,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    ready.tokensAxis,ready.hidden,ready.experts,dot16_available]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hx)
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hr)

#axiomsClean score_memory
#axiomsClean score_registers
#axiomsClean score_safe
end
end VeriTile.Triton.FP.MoEPacked
