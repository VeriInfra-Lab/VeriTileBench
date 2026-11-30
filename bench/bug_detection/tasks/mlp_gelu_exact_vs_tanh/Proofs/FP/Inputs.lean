import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Source

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.mlp_gelu_exact_vs_tanh
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7200000
set_option linter.unusedSimpArgs false

def axisState (s : State Carrier) : State Carrier :=
  ((s.setReg "r" .nat [16] (fun i=>i.1.val)).setReg "h" .nat [2048] (fun i=>i.1.val)).setReg
    "j" .nat [1024] (fun i=>i.1.val)

theorem setup_run (M : Algebra Carrier) (s : State Carrier) : run M setupCode s=some (axisState s) := by
  simp [setupCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalOp_unfold,Option.bind,axisState] <;> rfl

theorem setup_regs (s : State Carrier) : Axes (axisState s) := by
  constructor <;> simp [axisState,State.setReg]

theorem setup_safe (M : Algebra Carrier) (b : RegionName → Nat) (s : State Carrier) :
    Safety.traceSafeList M b setupCode s := by
  simp [setupCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeOp.eq_def,
    step,evalExpr,evalOp_unfold,Option.bind]

def loadState (s : State Carrier) : State Carrier :=
  ((s.setReg "x" .bf16 [16,2048] (inputTile s.mem)).setReg "wg" .bf16 [2048,1024]
    (firstWeight s.mem "gate")).setReg "wu" .bf16 [2048,1024] (firstWeight s.mem "up")

theorem load_run (M : Algebra Carrier) (s : State Carrier) (known : Axes s) :
    run M loadCode s=some (loadState s) := by
  simp [loadCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,
    numeric,natLt,natLe,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    known.row,known.hidden,known.col,loadState,inputTile,firstWeight] <;> rfl

structure Loaded (s : State Carrier) : Prop where
  axes : Axes s
  x : s.regs .bf16 [16,2048] "x"=some (inputTile s.mem)
  g : s.regs .bf16 [2048,1024] "wg"=some (firstWeight s.mem "gate")
  u : s.regs .bf16 [2048,1024] "wu"=some (firstWeight s.mem "up")

theorem loaded (s : State Carrier) (known : Axes s) : Loaded (loadState s) := by
  constructor
  · constructor <;> simp [loadState,State.setReg,known.row,known.hidden,known.col]
  · rfl
  · rfl
  · rfl

theorem input_safe (M : Algebra Carrier) (b : RegionName → Nat) (valid : Bounds b)
    (s : State Carrier) (known : Axes s) : Safety.traceSafeList M b loadCode s := by
  simp [loadCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    step,run,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,
    numeric,natLt,natLe,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    known.row,known.hidden,known.col]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have hi:=i.isLt; have hj:=j.isLt; exact Nat.lt_of_lt_of_le (by omega) valid.input)
    | (intro i j; have hi:=i.isLt; have hj:=j.isLt; exact Nat.lt_of_lt_of_le (by omega) valid.gate)
    | (intro i j; have hi:=i.isLt; have hj:=j.isLt; exact Nat.lt_of_lt_of_le (by omega) valid.up)

def loadDown (s : State Carrier) : State Carrier :=
  s.setReg "wd" .bf16 [1024,2048] (downWeight s.mem)

theorem down_run (M : Algebra Carrier) (s : State Carrier) (known : Axes s) :
    run M downLoadCode s=some (loadDown s) := by
  simp [downLoadCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,
    numeric,natLt,natLe,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    known.hidden,known.col,loadDown,downWeight] <;> rfl

theorem down_safe (M : Algebra Carrier) (b : RegionName → Nat) (valid : Bounds b)
    (s : State Carrier) (known : Axes s) : Safety.traceSafeList M b downLoadCode s := by
  simp [downLoadCode,program,source,Kernels.original,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    step,run,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,
    numeric,natLt,natLe,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    known.hidden,known.col]
  intro i j
  have hi:=i.isLt
  have hj:=j.isLt
  exact Nat.lt_of_lt_of_le (by omega) valid.down

#axiomsClean input_safe
#axiomsClean down_safe
end
end VeriTile.Triton.FP.GeluComparison
