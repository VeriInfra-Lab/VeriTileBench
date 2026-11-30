import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Traces
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Config
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem candidate16_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate16.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_16" := wide.b84
  simp [candidate16,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate16,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+8192<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate16_safe

theorem candidate17_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate17.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_17" := wide.b85
  simp [candidate17,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate17,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+8704<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate17_safe

theorem candidate18_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate18.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_18" := wide.b86
  simp [candidate18,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate18,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+9216<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate18_safe

theorem candidate19_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate19.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_19" := wide.b87
  simp [candidate19,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate19,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+9728<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate19_safe

theorem candidate20_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate20.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_20" := wide.b88
  simp [candidate20,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate20,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+10240<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate20_safe

theorem candidate21_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate21.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_21" := wide.b89
  simp [candidate21,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate21,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+10752<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate21_safe

theorem candidate22_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate22.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_22" := wide.b90
  simp [candidate22,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate22,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+11264<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate22_safe

theorem candidate23_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate23.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_23" := wide.b91
  simp [candidate23,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate23,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+11776<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate23_safe

theorem candidate24_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate24.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_24" := wide.b92
  simp [candidate24,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate24,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+12288<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate24_safe

theorem candidate25_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate25.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_25" := wide.b93
  simp [candidate25,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate25,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+12800<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate25_safe

theorem candidate26_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate26.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_26" := wide.b94
  simp [candidate26,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate26,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+13312<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate26_safe

theorem candidate27_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate27.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_27" := wide.b95
  simp [candidate27,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate27,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+13824<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate27_safe

theorem candidate28_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate28.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_28" := wide.b96
  simp [candidate28,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate28,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+14336<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate28_safe

theorem candidate29_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate29.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_29" := wide.b97
  simp [candidate29,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate29,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+14848<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate29_safe

theorem candidate30_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate30.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_30" := wide.b98
  simp [candidate30,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate30,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+15360<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate30_safe

theorem candidate31_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds candidate31.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "candidate_vto_copy_31" := wide.b99
  simp [candidate31,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate31,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+15872<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean candidate31_safe

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
