import bench.bug_detection.tasks.mlp_tf32_matmul.Proofs.FP.Stages
namespace VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
theorem original_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 131072≤bounds "x") (hw : 4194304≤bounds "weight")
    (ho : 131072≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalSource 64 2048 2048).surfaceBody initial := by
  simp [originalSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ieee_supported,tf32_supported]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs]
  refine ⟨?_,?_,?_⟩
  · intro i j
    change i.val*2048+j.val < bounds "x"
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j
    change j.val*2048+i.val < bounds "weight"
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j
    change i.val*2048+j.val < bounds "out"
    have hi := i.isLt
    have hj := j.isLt
    omega
#axiomsClean original_safe
theorem candidate_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 131072≤bounds "x") (hw : 4194304≤bounds "weight")
    (ho : 131072≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateSource 64 2048 2048).surfaceBody initial := by
  simp [candidateSource,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ieee_supported,tf32_supported]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,natLt,natLe,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs]
  refine ⟨?_,?_,?_⟩
  · intro i j
    change i.val*2048+j.val < bounds "x"
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j
    change j.val*2048+i.val < bounds "weight"
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j
    change i.val*2048+j.val < bounds "out"
    have hi := i.isLt
    have hj := j.isLt
    omega
#axiomsClean candidate_safe
end
end VeriTile.Bench.BugDetection.mlp_tf32_matmul.SourceGraph
