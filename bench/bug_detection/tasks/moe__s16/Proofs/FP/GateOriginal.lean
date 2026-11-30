import bench.bug_detection.tasks.moe__s16.Proofs.FP.ProjectionInput
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.Generic (DotOracle DotSupport)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def gateMatrix (mem : RegionName→Nat→Cell Carrier) (region : RegionName) (expert : Nat) :
    Values Carrier .bf16 [2048,640] :=
  fun j=>(mem region (expert*1310720+j.2.1.val*2048+j.1.val)).read .bf16

def castDot (M : Algebra Carrier) (dot : DotOracle) {m k n : Nat}
    (x : Values Carrier .bf16 [m,k]) (w : Values Carrier .bf16 [k,n]) : Values Carrier .bf16 [m,n] :=
  fun i=>M.cast none .fp32 .bf16 (dot x w i)

structure GateReady (tokens expert : Nat) (s : State Carrier) : Prop where
  axes : Axes tokens s
  expertReg : s.regs .nat [] "expert"=some (fun _=>expert)
  inputReg : s.regs .bf16 [tokens,2048] "xin"=some (xValues tokens s.mem)

theorem projection_setup_gate (M : Algebra Carrier) (tokens expert : Nat) (word : Carrier)
    (s : State Carrier) (axes : Axes tokens s) (current : s.regs .nat [] "expert"=some (fun _=>expert)) :
    GateReady tokens expert (projectionSetup M tokens word s) := by
  constructor
  · constructor <;> simp [projectionSetup,State.setReg,axes.tokensAxis,axes.hidden,axes.experts,axes.slots,axes.intermediate]
  · simpa [projectionSetup,State.setReg] using current
  · simp [projectionSetup,State.setReg]

def gateCodeOriginal (tokens : Nat) := (projectionTail Bool.false tokens).take 4

def separateGates (M : Algebra Carrier) (dot : DotOracle) (tokens expert : Nat) (s : State Carrier) : State Carrier :=
  let gate := gateMatrix s.mem "gate" expert
  let up := gateMatrix s.mem "up" expert
  let withG := s.setReg "wg" .bf16 [2048,640] gate
  let withU := withG.setReg "wu" .bf16 [2048,640] up
  let narrowG := withU.setReg "g" .bf16 [tokens,640] (castDot M dot (xValues tokens s.mem) gate)
  narrowG.setReg "u" .bf16 [tokens,640] (castDot M dot (xValues tokens s.mem) up)

theorem old_gate_run (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens expert : Nat) (s : State Carrier) (ready : GateReady tokens expert s) :
    run M (gateCodeOriginal tokens) s=some (separateGates M dot tokens expert s) := by
  unfold DotSupport at supports
  simp [gateCodeOriginal,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,numeric,bop,Region.cast,
    ComputeDType.eraseDType,State.setReg,Broadcast.leftIndex,Broadcast.rightIndex,ready.axes.hidden,
    ready.axes.intermediate,ready.expertReg,ready.inputReg,supports,separateGates,gateMatrix,castDot,
    ofFloat,toFloat,Function.comp_apply]
  rfl

theorem old_gate_safe (M : Algebra Carrier) (dot : DotOracle) (supports : DotSupport M dot)
    (tokens expert : Nat) (s : State Carrier) (ready : GateReady tokens expert s) (expertFits : expert<128)
    (b : RegionName→Nat) (hg : 167772160≤b "gate") (hu : 167772160≤b "up") :
    Safety.traceSafeList M b (gateCodeOriginal tokens) s := by
  unfold DotSupport at supports
  simp [gateCodeOriginal,projectionTail,projectionCode,branchBody,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,
    Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    Option.bind,Option.map,numeric,bop,Region.cast,ComputeDType.eraseDType,State.setReg,
    Broadcast.leftIndex,Broadcast.rightIndex,ready.axes.hidden,ready.axes.intermediate,ready.expertReg,
    ready.inputReg,supports]
  refine ⟨?_,?_⟩
  · intro i j
    have boundI := i.isLt
    have boundJ := j.isLt
    exact Nat.lt_of_lt_of_le (by omega) hg
  · intro i j
    have boundI := i.isLt
    have boundJ := j.isLt
    exact Nat.lt_of_lt_of_le (by omega) hu

#axiomsClean old_gate_run
#axiomsClean old_gate_safe
end
end VeriTile.Triton.FP.MoEPacked
