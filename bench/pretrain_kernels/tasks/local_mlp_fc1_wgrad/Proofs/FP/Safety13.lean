import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Execution13

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem safeCandidate12 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "candidate_vmul_4") (outBound : rows≤bounds "candidate_vto_copy_4") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate12 rows).surfaceBody s := by
  simp [stageCandidate12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate12

theorem safeCandidate13 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "candidate_vmul_5") (h1 : 1572864≤bounds "candidate_vto_copy") (outBound : rows≤bounds "candidate_vsilu_backward") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate13 rows).surfaceBody s := by
  simp [stageCandidate13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate13

theorem safeCandidate14 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤1572864) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "candidate_vsilu_backward") (outBound : rows≤bounds "candidate_vto_copy_5") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate14 rows).surfaceBody s := by
  simp [stageCandidate14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate14

theorem safeCandidate15 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤3145728) (bounds : RegionName → Nat)
    (h0 : 1572864≤bounds "candidate_vto_copy_5") (h1 : 1572864≤bounds "candidate_vto_copy_4") (outBound : rows≤bounds "candidate_vcat_1") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate15 rows).surfaceBody s := by
  simp [stageCandidate15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate15

end
end VeriTile.Triton.FP.MLPBackwardFC1
