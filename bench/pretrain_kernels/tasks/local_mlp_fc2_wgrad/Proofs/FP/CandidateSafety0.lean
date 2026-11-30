import bench.pretrain_kernels.tasks.local_mlp_fc2_wgrad.Proofs.FP.CandidateExecution0

namespace VeriTile.Triton.FP.MLPConcatWgrad
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6000

theorem safeCandidate0 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤12582912) (bounds : RegionName → Nat)
    (h0 : 12582912≤bounds "parameter0") (outBound : rows≤bounds "candidate_vmul") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate0 rows).surfaceBody s := by
  simp [stageCandidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate0

theorem safeCandidate1 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤12582912) (bounds : RegionName → Nat)
    (h0 : 12582912≤bounds "parameter1") (outBound : rows≤bounds "candidate_vmul_1") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate1 rows).surfaceBody s := by
  simp [stageCandidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate1

theorem safeCandidate2 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤25165824) (bounds : RegionName → Nat)
    (h0 : 12582912≤bounds "candidate_vmul") (h1 : 12582912≤bounds "candidate_vmul_1") (outBound : rows≤bounds "candidate_vcat") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate2 rows).surfaceBody s := by
  simp [stageCandidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate2

theorem safeCandidate3 (rest : Algebra Carrier) (rows : Nat) (bounded : rows≤256) (bounds : RegionName → Nat)
    (h0 : 524288≤bounds "input0") (h1 : 25165824≤bounds "candidate_vcat") (outBound : rows * 12288≤bounds "candidate_vmm") (s : State Carrier) :
    Safety.traceSafeList (profile rest) bounds (stageCandidate3 rows).surfaceBody s := by
  simp [stageCandidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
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

#axiomsClean safeCandidate3

end
end VeriTile.Triton.FP.MLPConcatWgrad
