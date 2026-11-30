import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution01

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem safeOriginal4 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤256) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input0") (h1 : 12582912≤bounds "vmul_1") (outBound : rows * 6144≤bounds "vmm_1") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal4 rows).surfaceBody s := by
  simp [stageOriginal4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,supports]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) h0)
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) h1)
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) outBound)

#axiomsClean safeOriginal4

theorem safeOriginal5 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "vmm") (outBound : rows≤bounds "vto_copy") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal5 rows).surfaceBody s := by
  simp [stageOriginal5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) h0)
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) outBound)

#axiomsClean safeOriginal5

theorem safeOriginal6 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "vmm_1") (outBound : rows≤bounds "vto_copy_1") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal6 rows).surfaceBody s := by
  simp [stageOriginal6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) h0)
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) outBound)

#axiomsClean safeOriginal6

theorem safeOriginal7 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤256) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input1") (h1 : 12582912≤bounds "vmul_2") (outBound : rows * 6144≤bounds "vmm_3") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal7 rows).surfaceBody s := by
  simp [stageOriginal7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,
    bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv,supports]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) h0)
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) h1)
    | (intro i j; have hi := i.isLt; have hj := j.isLt; exact Nat.lt_of_lt_of_le (by omega) outBound)

#axiomsClean safeOriginal7

end
end VeriTile.Triton.FP.MLPBackwardFC1
