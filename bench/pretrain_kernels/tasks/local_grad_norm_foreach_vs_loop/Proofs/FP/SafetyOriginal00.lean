import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Traces
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Config
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original0_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original0.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy" := wide.b2
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+0<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original0_safe

theorem original1_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original1.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy" := wide.b2
  have h1 : 1≤bounds "vlinalg_vector_norm" := wide.b3
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original1_safe

theorem original2_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original2.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_1" := wide.b4
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+512<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original2_safe

theorem original3_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original3.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_1" := wide.b4
  have h1 : 1≤bounds "vlinalg_vector_norm_1" := wide.b5
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original3_safe

theorem original4_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original4.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_2" := wide.b6
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+1024<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original4_safe

theorem original5_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original5.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_2" := wide.b6
  have h1 : 1≤bounds "vlinalg_vector_norm_2" := wide.b7
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original5_safe

theorem original6_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original6.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_3" := wide.b8
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+1536<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original6_safe

theorem original7_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original7.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_3" := wide.b8
  have h1 : 1≤bounds "vlinalg_vector_norm_3" := wide.b9
  simp [original7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original7_safe

theorem original8_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original8.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_4" := wide.b10
  simp [original8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+2048<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original8_safe

theorem original9_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original9.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_4" := wide.b10
  have h1 : 1≤bounds "vlinalg_vector_norm_4" := wide.b11
  simp [original9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original9_safe

theorem original10_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original10.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_5" := wide.b12
  simp [original10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+2560<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original10_safe

theorem original11_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original11.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_5" := wide.b12
  have h1 : 1≤bounds "vlinalg_vector_norm_5" := wide.b13
  simp [original11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original11_safe

theorem original12_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original12.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_6" := wide.b14
  simp [original12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+3072<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original12_safe

theorem original13_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original13.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_6" := wide.b14
  have h1 : 1≤bounds "vlinalg_vector_norm_6" := wide.b15
  simp [original13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original13_safe

theorem original14_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original14.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_7" := wide.b16
  simp [original14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro i
    have bound : i.val+3584<16384 := by have hi:=i.isLt;omega
    exact bound.trans_le h0
  · intro i
    exact i.isLt.trans_le h1
#axiomsClean original14_safe

theorem original15_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original15.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_7" := wide.b16
  have h1 : 1≤bounds "vlinalg_vector_norm_7" := wide.b17
  simp [original15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals dsimp only [State.setReg,Option.bind]
  all_goals try simp
  · intro offsets same
    have eq : offsets=(fun i : TileIndex [1,512] => i.2.1.val) := (Option.some.inj same).symm
    subst offsets
    intro i _
    exact i.isLt.trans_le h0
  · exact (by decide : 0<1).trans_le h1
#axiomsClean original15_safe

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
