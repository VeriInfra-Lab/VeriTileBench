import bench.bug_detection.tasks.moe__s16.Proofs.FP.Activation
import bench.bug_detection.tasks.moe__s16.Proofs.FP.Prefix
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic (DotOracle DotSupport)
open VeriTile.Triton.FP.MoETopKRenorm (p32 activationWith matrixScatter matrixScatter_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

structure SharedReady (tokens : Nat) (s : State Carrier) : Prop where
  axes : Axes tokens s
  x : s.regs .bf16 [tokens,2048] "x"=some (xValues tokens s.mem)

def sharedGate (mem : RegionName→Nat→Cell Carrier) (zone : RegionName) : Values Carrier .bf16 [2048,512] :=
  fun i=>(mem zone (i.2.1.val*2048+i.1.val)).read .bf16

def sharedDown (mem : RegionName→Nat→Cell Carrier) : Values Carrier .bf16 [512,2048] :=
  fun i=>(mem "shared_down" (i.2.1.val*512+i.1.val)).read .bf16

def sharedAct (M : Algebra Carrier) (dot : DotOracle) (tokens : Nat) (mem : RegionName→Nat→Cell Carrier) :
    Values Carrier .bf16 [tokens,512] :=
  let g := castDot M dot (xValues tokens mem) (sharedGate mem "shared_gate")
  let u := castDot M dot (xValues tokens mem) (sharedGate mem "shared_up")
  fun i=>activationWith M (g i) (u i)

def sharedDelta (M : Algebra Carrier) (dot : DotOracle) (tokens : Nat) (mem : RegionName→Nat→Cell Carrier) :
    Values Carrier .bf16 [tokens,2048] :=
  castDot M dot (sharedAct M dot tokens mem) (sharedDown mem)

def sharedCalcCode (tokens : Nat) := (sharedCode tokens).take 9

def sharedStoreCode (tokens : Nat) := (sharedCode tokens).drop 9

theorem shared_parts (tokens : Nat) :
    sharedCode tokens=sharedCalcCode tokens++sharedStoreCode tokens := rfl

def sharedCalc (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (s : State Carrier) (ready : SharedReady tokens s) :
    {t : State Carrier // run M (sharedCalcCode tokens) s=some t} := by
  unfold DotSupport at supports
  refine ⟨?_,?_⟩
  swap
  simp [sharedCalcCode,sharedCode,originalTemplate,ComputeKernel.surfaceBody,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,ready.axes.hidden,ready.x,supports,toFloat,ofFloat,Function.comp_apply]
  rfl

theorem shared_calc_memory (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (s : State Carrier) (ready : SharedReady tokens s) :
    (sharedCalc M dot supports tokens s ready).val.mem=s.mem := rfl

theorem shared_calc_regs (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (s : State Carrier) (ready : SharedReady tokens s) :
    (sharedCalc M dot supports tokens s ready).val.regs .bf16 [tokens,2048] "shared" =
      some (sharedDelta M dot tokens s.mem) := by
  simp [sharedCalc,State.setReg,sharedDelta,sharedAct,sharedGate,sharedDown,castDot,
    MoETopKRenorm.siluWith,activationWith,toFloat,ofFloat,Function.comp_apply,bop,
    Broadcast.leftIndex,Broadcast.rightIndex] <;> rfl

theorem shared_calc_axes (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (s : State Carrier) (ready : SharedReady tokens s) :
    Axes tokens (sharedCalc M dot supports tokens s ready).val := by
  constructor <;> simp [sharedCalc,State.setReg,ready.axes.tokensAxis,ready.axes.hidden,ready.axes.experts,
    ready.axes.slots,ready.axes.intermediate]

theorem shared_calc_safe (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens : Nat) (s : State Carrier) (ready : SharedReady tokens s)
    (b : RegionName→Nat) (bound : Fits tokens b) :
    Safety.traceSafeList M b (sharedCalcCode tokens) s := by
  unfold DotSupport at supports
  simp [sharedCalcCode,sharedCode,originalTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,ready.axes.hidden,ready.x,supports]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) bound.sharedGate)
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) bound.sharedUp)
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) bound.sharedDown)

#axiomsClean shared_calc_memory
#axiomsClean shared_calc_regs
#axiomsClean shared_calc_safe
end
end VeriTile.Triton.FP.MoEPacked
