import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Traces
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Config
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original64_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original64.surfaceBody initial := by
  have h0 : 1≤bounds "vlinalg_vector_norm" := wide.b3
  have h1 : 1≤bounds "vlinalg_vector_norm_1" := wide.b5
  have h2 : 1≤bounds "vlinalg_vector_norm_2" := wide.b7
  have h3 : 1≤bounds "vlinalg_vector_norm_3" := wide.b9
  have h4 : 1≤bounds "vlinalg_vector_norm_4" := wide.b11
  have h5 : 1≤bounds "vlinalg_vector_norm_5" := wide.b13
  have h6 : 1≤bounds "vlinalg_vector_norm_6" := wide.b15
  have h7 : 1≤bounds "vlinalg_vector_norm_7" := wide.b17
  have h8 : 1≤bounds "vlinalg_vector_norm_8" := wide.b19
  have h9 : 1≤bounds "vlinalg_vector_norm_9" := wide.b21
  have h10 : 1≤bounds "vlinalg_vector_norm_10" := wide.b23
  have h11 : 1≤bounds "vlinalg_vector_norm_11" := wide.b25
  have h12 : 1≤bounds "vlinalg_vector_norm_12" := wide.b27
  have h13 : 1≤bounds "vlinalg_vector_norm_13" := wide.b29
  have h14 : 1≤bounds "vlinalg_vector_norm_14" := wide.b31
  have h15 : 1≤bounds "vlinalg_vector_norm_15" := wide.b33
  have h16 : 1≤bounds "vlinalg_vector_norm_16" := wide.b35
  have h17 : 1≤bounds "vlinalg_vector_norm_17" := wide.b37
  have h18 : 1≤bounds "vlinalg_vector_norm_18" := wide.b39
  have h19 : 1≤bounds "vlinalg_vector_norm_19" := wide.b41
  have h20 : 1≤bounds "vlinalg_vector_norm_20" := wide.b43
  have h21 : 1≤bounds "vlinalg_vector_norm_21" := wide.b45
  have h22 : 1≤bounds "vlinalg_vector_norm_22" := wide.b47
  have h23 : 1≤bounds "vlinalg_vector_norm_23" := wide.b49
  have h24 : 1≤bounds "vlinalg_vector_norm_24" := wide.b51
  have h25 : 1≤bounds "vlinalg_vector_norm_25" := wide.b53
  have h26 : 1≤bounds "vlinalg_vector_norm_26" := wide.b55
  have h27 : 1≤bounds "vlinalg_vector_norm_27" := wide.b57
  have h28 : 1≤bounds "vlinalg_vector_norm_28" := wide.b59
  have h29 : 1≤bounds "vlinalg_vector_norm_29" := wide.b61
  have h30 : 1≤bounds "vlinalg_vector_norm_30" := wide.b63
  have h31 : 1≤bounds "vlinalg_vector_norm_31" := wide.b65
  have h32 : 32≤bounds "vstack" := wide.b66
  simp [original64,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original64,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first
    | exact (by decide : 0<1).trans_le h0
    | exact (by decide : 0<1).trans_le h1
    | exact (by decide : 0<1).trans_le h2
    | exact (by decide : 0<1).trans_le h3
    | exact (by decide : 0<1).trans_le h4
    | exact (by decide : 0<1).trans_le h5
    | exact (by decide : 0<1).trans_le h6
    | exact (by decide : 0<1).trans_le h7
    | exact (by decide : 0<1).trans_le h8
    | exact (by decide : 0<1).trans_le h9
    | exact (by decide : 0<1).trans_le h10
    | exact (by decide : 0<1).trans_le h11
    | exact (by decide : 0<1).trans_le h12
    | exact (by decide : 0<1).trans_le h13
    | exact (by decide : 0<1).trans_le h14
    | exact (by decide : 0<1).trans_le h15
    | exact (by decide : 0<1).trans_le h16
    | exact (by decide : 0<1).trans_le h17
    | exact (by decide : 0<1).trans_le h18
    | exact (by decide : 0<1).trans_le h19
    | exact (by decide : 0<1).trans_le h20
    | exact (by decide : 0<1).trans_le h21
    | exact (by decide : 0<1).trans_le h22
    | exact (by decide : 0<1).trans_le h23
    | exact (by decide : 0<1).trans_le h24
    | exact (by decide : 0<1).trans_le h25
    | exact (by decide : 0<1).trans_le h26
    | exact (by decide : 0<1).trans_le h27
    | exact (by decide : 0<1).trans_le h28
    | exact (by decide : 0<1).trans_le h29
    | exact (by decide : 0<1).trans_le h30
    | exact (by decide : 0<1).trans_le h31
    | (intro i; exact i.isLt.trans_le h32)
#axiomsClean original64_safe

theorem original65_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original65.surfaceBody initial := by
  have h0 : 32≤bounds "vstack" := wide.b66
  have h1 : 32≤bounds "vto_copy_32" := wide.b67
  simp [original65,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original65,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    first | exact i.isLt.trans_le h0 | exact (Nat.mod_lt _ (by decide : 0<32)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original65_safe

theorem original66_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original66.surfaceBody initial := by
  have h0 : 32≤bounds "vto_copy_32" := wide.b67
  have h1 : 32≤bounds "out" := wide.b1
  simp [original66,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original66,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    first | exact i.isLt.trans_le h0 | exact (Nat.mod_lt _ (by decide : 0<32)).trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original66_safe

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
