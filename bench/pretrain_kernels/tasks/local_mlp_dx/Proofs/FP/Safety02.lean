import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Execution02

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem safeOriginal8 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤256) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input1") (h1 : 12582912≤bounds "vmul_2") (outBound : rows * 6144≤bounds "vmm_3") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal8 rows).surfaceBody s := by
  simp [stageOriginal8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeOriginal8

theorem safeOriginal9 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "vmm_3") (outBound : rows≤bounds "vto_copy_3") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal9 rows).surfaceBody s := by
  simp [stageOriginal9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeOriginal9

theorem safeOriginal10 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "vto_copy_3") (h1 : 1572864≤bounds "vsilu") (outBound : rows≤bounds "vmul_4") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal10 rows).surfaceBody s := by
  simp [stageOriginal10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) h1)
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) outBound)

#axiomsClean safeOriginal10

theorem safeOriginal11 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "vto_copy_3") (h1 : 1572864≤bounds "vto_copy_1") (outBound : rows≤bounds "vmul_5") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageOriginal11 rows).surfaceBody s := by
  simp [stageOriginal11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) h1)
    | (intro i; have hi := i.isLt; exact Nat.lt_of_lt_of_le (by omega) outBound)

#axiomsClean safeOriginal11

end
end VeriTile.Triton.FP.MLPBackwardDX
