import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Traces
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Config
namespace VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original48_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original48.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_24" := wide.b50
  simp [original48,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original48,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original48_safe

theorem original49_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original49.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_24" := wide.b50
  have h1 : 1≤bounds "vlinalg_vector_norm_24" := wide.b51
  simp [original49,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original49,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original49_safe

theorem original50_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original50.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_25" := wide.b52
  simp [original50,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original50,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original50_safe

theorem original51_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original51.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_25" := wide.b52
  have h1 : 1≤bounds "vlinalg_vector_norm_25" := wide.b53
  simp [original51,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original51,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original51_safe

theorem original52_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original52.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_26" := wide.b54
  simp [original52,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original52,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original52_safe

theorem original53_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original53.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_26" := wide.b54
  have h1 : 1≤bounds "vlinalg_vector_norm_26" := wide.b55
  simp [original53,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original53,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original53_safe

theorem original54_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original54.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_27" := wide.b56
  simp [original54,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original54,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original54_safe

theorem original55_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original55.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_27" := wide.b56
  have h1 : 1≤bounds "vlinalg_vector_norm_27" := wide.b57
  simp [original55,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original55,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original55_safe

theorem original56_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original56.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_28" := wide.b58
  simp [original56,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original56,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original56_safe

theorem original57_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original57.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_28" := wide.b58
  have h1 : 1≤bounds "vlinalg_vector_norm_28" := wide.b59
  simp [original57,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original57,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original57_safe

theorem original58_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original58.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_29" := wide.b60
  simp [original58,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original58,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original58_safe

theorem original59_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original59.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_29" := wide.b60
  have h1 : 1≤bounds "vlinalg_vector_norm_29" := wide.b61
  simp [original59,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original59,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original59_safe

theorem original60_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original60.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_30" := wide.b62
  simp [original60,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original60,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original60_safe

theorem original61_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original61.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_30" := wide.b62
  have h1 : 1≤bounds "vlinalg_vector_norm_30" := wide.b63
  simp [original61,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original61,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original61_safe

theorem original62_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original62.surfaceBody initial := by
  have h0 : 16384≤bounds "input0" := wide.b0
  have h1 : 512≤bounds "vto_copy_31" := wide.b64
  simp [original62,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original62,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original62_safe

theorem original63_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat) (wide : Capacity bounds)
    (initial : State α) : Safety.traceSafeList (model M) bounds original63.surfaceBody initial := by
  have h0 : 512≤bounds "vto_copy_31" := wide.b64
  have h1 : 1≤bounds "vlinalg_vector_norm_31" := wide.b65
  simp [original63,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original63,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
#axiomsClean original63_safe

end
end VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph
