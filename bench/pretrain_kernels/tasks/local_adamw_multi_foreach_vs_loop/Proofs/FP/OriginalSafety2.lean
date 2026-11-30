import bench.pretrain_kernels.tasks.local_adamw_multi_foreach_vs_loop.Proofs.FP.OriginalStages2
namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem original128_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original128_read_bound0

theorem original128_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_14")
    (hw : 512≤bounds "vlerp_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds original128.surfaceBody initial := by
  simp [original128,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original128,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original128_read_bound0 i).trans_le h0
    )
#axiomsClean original128_safe

theorem original129_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_29") (initial : State α) :
    Safety.traceSafeList (model M) bounds original129.surfaceBody initial := by
  simp [original129,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original129,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original129_safe

theorem original130_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original130_read_bound0

theorem original130_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original130_read_bound1

theorem original130_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_29")
    (h1 : 512≤bounds "vto_copy_14")
    (hw : 512≤bounds "vaddcmul_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds original130.surfaceBody initial := by
  simp [original130,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original130,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original130_read_bound0 i).trans_le h0
    | exact (original130_read_bound1 i).trans_le h1
    )
#axiomsClean original130_safe

theorem original131_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original131_read_bound0

theorem original131_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_14")
    (hw : 512≤bounds "vsqrt_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds original131.surfaceBody initial := by
  simp [original131,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original131,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original131_read_bound0 i).trans_le h0
    )
#axiomsClean original131_safe

theorem original132_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original132_read_bound0

theorem original132_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_14")
    (hw : 512≤bounds "vdiv_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds original132.surfaceBody initial := by
  simp [original132,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original132,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original132_read_bound0 i).trans_le h0
    )
#axiomsClean original132_safe

theorem original133_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original133_read_bound0

theorem original133_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_14")
    (hw : 512≤bounds "vadd_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds original133.surfaceBody initial := by
  simp [original133,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original133,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original133_read_bound0 i).trans_le h0
    )
#axiomsClean original133_safe

theorem original134_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original134_read_bound0

theorem original134_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original134_read_bound1

theorem original134_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original134_read_bound2

theorem original134_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_28")
    (h1 : 512≤bounds "vlerp_14")
    (h2 : 512≤bounds "vadd_14")
    (hw : 512≤bounds "vaddcdiv_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds original134.surfaceBody initial := by
  simp [original134,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original134,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original134_read_bound0 i).trans_le h0
    | exact (original134_read_bound1 i).trans_le h1
    | exact (original134_read_bound2 i).trans_le h2
    )
#axiomsClean original134_safe

theorem original135_read_bound0 (i : Fin 512) : (i.val + 7680)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original135_read_bound0

theorem original135_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original135.surfaceBody initial := by
  simp [original135,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original135,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original135_read_bound0 i).trans_le h0
    )
#axiomsClean original135_safe

theorem original136_read_bound0 (i : Fin 512) : (i.val + 7680)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original136_read_bound0

theorem original136_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_30") (initial : State α) :
    Safety.traceSafeList (model M) bounds original136.surfaceBody initial := by
  simp [original136,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original136,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original136_read_bound0 i).trans_le h0
    )
#axiomsClean original136_safe

theorem original137_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original137_read_bound0

theorem original137_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_15")
    (hw : 512≤bounds "vlerp_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original137.surfaceBody initial := by
  simp [original137,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original137,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original137_read_bound0 i).trans_le h0
    )
#axiomsClean original137_safe

theorem original138_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_31") (initial : State α) :
    Safety.traceSafeList (model M) bounds original138.surfaceBody initial := by
  simp [original138,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original138,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original138_safe

theorem original139_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original139_read_bound0

theorem original139_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original139_read_bound1

theorem original139_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_31")
    (h1 : 512≤bounds "vto_copy_15")
    (hw : 512≤bounds "vaddcmul_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original139.surfaceBody initial := by
  simp [original139,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original139,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original139_read_bound0 i).trans_le h0
    | exact (original139_read_bound1 i).trans_le h1
    )
#axiomsClean original139_safe

theorem original140_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original140_read_bound0

theorem original140_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_15")
    (hw : 512≤bounds "vsqrt_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original140.surfaceBody initial := by
  simp [original140,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original140,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original140_read_bound0 i).trans_le h0
    )
#axiomsClean original140_safe

theorem original141_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original141_read_bound0

theorem original141_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_15")
    (hw : 512≤bounds "vdiv_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original141.surfaceBody initial := by
  simp [original141,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original141,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original141_read_bound0 i).trans_le h0
    )
#axiomsClean original141_safe

theorem original142_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original142_read_bound0

theorem original142_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_15")
    (hw : 512≤bounds "vadd_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original142.surfaceBody initial := by
  simp [original142,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original142,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original142_read_bound0 i).trans_le h0
    )
#axiomsClean original142_safe

theorem original143_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original143_read_bound0

theorem original143_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original143_read_bound1

theorem original143_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original143_read_bound2

theorem original143_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_30")
    (h1 : 512≤bounds "vlerp_15")
    (h2 : 512≤bounds "vadd_15")
    (hw : 512≤bounds "vaddcdiv_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds original143.surfaceBody initial := by
  simp [original143,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original143,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original143_read_bound0 i).trans_le h0
    | exact (original143_read_bound1 i).trans_le h1
    | exact (original143_read_bound2 i).trans_le h2
    )
#axiomsClean original143_safe

theorem original144_read_bound0 (i : Fin 512) : (i.val + 8192)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original144_read_bound0

theorem original144_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original144.surfaceBody initial := by
  simp [original144,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original144,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original144_read_bound0 i).trans_le h0
    )
#axiomsClean original144_safe

theorem original145_read_bound0 (i : Fin 512) : (i.val + 8192)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original145_read_bound0

theorem original145_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_32") (initial : State α) :
    Safety.traceSafeList (model M) bounds original145.surfaceBody initial := by
  simp [original145,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original145,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original145_read_bound0 i).trans_le h0
    )
#axiomsClean original145_safe

theorem original146_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original146_read_bound0

theorem original146_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_16")
    (hw : 512≤bounds "vlerp_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original146.surfaceBody initial := by
  simp [original146,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original146,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original146_read_bound0 i).trans_le h0
    )
#axiomsClean original146_safe

theorem original147_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_33") (initial : State α) :
    Safety.traceSafeList (model M) bounds original147.surfaceBody initial := by
  simp [original147,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original147,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original147_safe

theorem original148_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original148_read_bound0

theorem original148_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original148_read_bound1

theorem original148_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_33")
    (h1 : 512≤bounds "vto_copy_16")
    (hw : 512≤bounds "vaddcmul_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original148.surfaceBody initial := by
  simp [original148,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original148,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original148_read_bound0 i).trans_le h0
    | exact (original148_read_bound1 i).trans_le h1
    )
#axiomsClean original148_safe

theorem original149_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original149_read_bound0

theorem original149_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_16")
    (hw : 512≤bounds "vsqrt_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original149.surfaceBody initial := by
  simp [original149,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original149,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original149_read_bound0 i).trans_le h0
    )
#axiomsClean original149_safe

theorem original150_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original150_read_bound0

theorem original150_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_16")
    (hw : 512≤bounds "vdiv_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original150.surfaceBody initial := by
  simp [original150,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original150,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original150_read_bound0 i).trans_le h0
    )
#axiomsClean original150_safe

theorem original151_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original151_read_bound0

theorem original151_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_16")
    (hw : 512≤bounds "vadd_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original151.surfaceBody initial := by
  simp [original151,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original151,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original151_read_bound0 i).trans_le h0
    )
#axiomsClean original151_safe

theorem original152_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original152_read_bound0

theorem original152_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original152_read_bound1

theorem original152_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original152_read_bound2

theorem original152_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_32")
    (h1 : 512≤bounds "vlerp_16")
    (h2 : 512≤bounds "vadd_16")
    (hw : 512≤bounds "vaddcdiv_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds original152.surfaceBody initial := by
  simp [original152,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original152,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original152_read_bound0 i).trans_le h0
    | exact (original152_read_bound1 i).trans_le h1
    | exact (original152_read_bound2 i).trans_le h2
    )
#axiomsClean original152_safe

theorem original153_read_bound0 (i : Fin 512) : (i.val + 8704)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original153_read_bound0

theorem original153_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original153.surfaceBody initial := by
  simp [original153,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original153,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original153_read_bound0 i).trans_le h0
    )
#axiomsClean original153_safe

theorem original154_read_bound0 (i : Fin 512) : (i.val + 8704)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original154_read_bound0

theorem original154_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_34") (initial : State α) :
    Safety.traceSafeList (model M) bounds original154.surfaceBody initial := by
  simp [original154,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original154,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original154_read_bound0 i).trans_le h0
    )
#axiomsClean original154_safe

theorem original155_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original155_read_bound0

theorem original155_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_17")
    (hw : 512≤bounds "vlerp_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original155.surfaceBody initial := by
  simp [original155,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original155,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original155_read_bound0 i).trans_le h0
    )
#axiomsClean original155_safe

theorem original156_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_35") (initial : State α) :
    Safety.traceSafeList (model M) bounds original156.surfaceBody initial := by
  simp [original156,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original156,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original156_safe

theorem original157_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original157_read_bound0

theorem original157_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original157_read_bound1

theorem original157_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_35")
    (h1 : 512≤bounds "vto_copy_17")
    (hw : 512≤bounds "vaddcmul_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original157.surfaceBody initial := by
  simp [original157,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original157,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original157_read_bound0 i).trans_le h0
    | exact (original157_read_bound1 i).trans_le h1
    )
#axiomsClean original157_safe

theorem original158_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original158_read_bound0

theorem original158_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_17")
    (hw : 512≤bounds "vsqrt_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original158.surfaceBody initial := by
  simp [original158,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original158,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original158_read_bound0 i).trans_le h0
    )
#axiomsClean original158_safe

theorem original159_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original159_read_bound0

theorem original159_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_17")
    (hw : 512≤bounds "vdiv_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original159.surfaceBody initial := by
  simp [original159,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original159,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original159_read_bound0 i).trans_le h0
    )
#axiomsClean original159_safe

theorem original160_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original160_read_bound0

theorem original160_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_17")
    (hw : 512≤bounds "vadd_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original160.surfaceBody initial := by
  simp [original160,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original160,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original160_read_bound0 i).trans_le h0
    )
#axiomsClean original160_safe

theorem original161_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original161_read_bound0

theorem original161_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original161_read_bound1

theorem original161_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original161_read_bound2

theorem original161_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_34")
    (h1 : 512≤bounds "vlerp_17")
    (h2 : 512≤bounds "vadd_17")
    (hw : 512≤bounds "vaddcdiv_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds original161.surfaceBody initial := by
  simp [original161,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original161,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original161_read_bound0 i).trans_le h0
    | exact (original161_read_bound1 i).trans_le h1
    | exact (original161_read_bound2 i).trans_le h2
    )
#axiomsClean original161_safe

theorem original162_read_bound0 (i : Fin 512) : (i.val + 9216)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original162_read_bound0

theorem original162_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original162.surfaceBody initial := by
  simp [original162,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original162,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original162_read_bound0 i).trans_le h0
    )
#axiomsClean original162_safe

theorem original163_read_bound0 (i : Fin 512) : (i.val + 9216)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original163_read_bound0

theorem original163_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_36") (initial : State α) :
    Safety.traceSafeList (model M) bounds original163.surfaceBody initial := by
  simp [original163,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original163,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original163_read_bound0 i).trans_le h0
    )
#axiomsClean original163_safe

theorem original164_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original164_read_bound0

theorem original164_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_18")
    (hw : 512≤bounds "vlerp_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original164.surfaceBody initial := by
  simp [original164,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original164,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original164_read_bound0 i).trans_le h0
    )
#axiomsClean original164_safe

theorem original165_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_37") (initial : State α) :
    Safety.traceSafeList (model M) bounds original165.surfaceBody initial := by
  simp [original165,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original165,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original165_safe

theorem original166_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original166_read_bound0

theorem original166_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original166_read_bound1

theorem original166_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_37")
    (h1 : 512≤bounds "vto_copy_18")
    (hw : 512≤bounds "vaddcmul_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original166.surfaceBody initial := by
  simp [original166,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original166,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original166_read_bound0 i).trans_le h0
    | exact (original166_read_bound1 i).trans_le h1
    )
#axiomsClean original166_safe

theorem original167_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original167_read_bound0

theorem original167_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_18")
    (hw : 512≤bounds "vsqrt_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original167.surfaceBody initial := by
  simp [original167,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original167,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original167_read_bound0 i).trans_le h0
    )
#axiomsClean original167_safe

theorem original168_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original168_read_bound0

theorem original168_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_18")
    (hw : 512≤bounds "vdiv_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original168.surfaceBody initial := by
  simp [original168,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original168,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original168_read_bound0 i).trans_le h0
    )
#axiomsClean original168_safe

theorem original169_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original169_read_bound0

theorem original169_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_18")
    (hw : 512≤bounds "vadd_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original169.surfaceBody initial := by
  simp [original169,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original169,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original169_read_bound0 i).trans_le h0
    )
#axiomsClean original169_safe

theorem original170_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original170_read_bound0

theorem original170_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original170_read_bound1

theorem original170_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original170_read_bound2

theorem original170_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_36")
    (h1 : 512≤bounds "vlerp_18")
    (h2 : 512≤bounds "vadd_18")
    (hw : 512≤bounds "vaddcdiv_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds original170.surfaceBody initial := by
  simp [original170,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original170,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original170_read_bound0 i).trans_le h0
    | exact (original170_read_bound1 i).trans_le h1
    | exact (original170_read_bound2 i).trans_le h2
    )
#axiomsClean original170_safe

theorem original171_read_bound0 (i : Fin 512) : (i.val + 9728)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original171_read_bound0

theorem original171_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original171.surfaceBody initial := by
  simp [original171,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original171,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original171_read_bound0 i).trans_le h0
    )
#axiomsClean original171_safe

theorem original172_read_bound0 (i : Fin 512) : (i.val + 9728)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original172_read_bound0

theorem original172_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_38") (initial : State α) :
    Safety.traceSafeList (model M) bounds original172.surfaceBody initial := by
  simp [original172,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original172,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original172_read_bound0 i).trans_le h0
    )
#axiomsClean original172_safe

theorem original173_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original173_read_bound0

theorem original173_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_19")
    (hw : 512≤bounds "vlerp_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original173.surfaceBody initial := by
  simp [original173,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original173,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original173_read_bound0 i).trans_le h0
    )
#axiomsClean original173_safe

theorem original174_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_39") (initial : State α) :
    Safety.traceSafeList (model M) bounds original174.surfaceBody initial := by
  simp [original174,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original174,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original174_safe

theorem original175_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original175_read_bound0

theorem original175_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original175_read_bound1

theorem original175_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_39")
    (h1 : 512≤bounds "vto_copy_19")
    (hw : 512≤bounds "vaddcmul_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original175.surfaceBody initial := by
  simp [original175,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original175,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original175_read_bound0 i).trans_le h0
    | exact (original175_read_bound1 i).trans_le h1
    )
#axiomsClean original175_safe

theorem original176_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original176_read_bound0

theorem original176_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_19")
    (hw : 512≤bounds "vsqrt_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original176.surfaceBody initial := by
  simp [original176,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original176,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original176_read_bound0 i).trans_le h0
    )
#axiomsClean original176_safe

theorem original177_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original177_read_bound0

theorem original177_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_19")
    (hw : 512≤bounds "vdiv_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original177.surfaceBody initial := by
  simp [original177,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original177,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original177_read_bound0 i).trans_le h0
    )
#axiomsClean original177_safe

theorem original178_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original178_read_bound0

theorem original178_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_19")
    (hw : 512≤bounds "vadd_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original178.surfaceBody initial := by
  simp [original178,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original178,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original178_read_bound0 i).trans_le h0
    )
#axiomsClean original178_safe

theorem original179_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original179_read_bound0

theorem original179_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original179_read_bound1

theorem original179_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original179_read_bound2

theorem original179_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_38")
    (h1 : 512≤bounds "vlerp_19")
    (h2 : 512≤bounds "vadd_19")
    (hw : 512≤bounds "vaddcdiv_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds original179.surfaceBody initial := by
  simp [original179,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original179,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original179_read_bound0 i).trans_le h0
    | exact (original179_read_bound1 i).trans_le h1
    | exact (original179_read_bound2 i).trans_le h2
    )
#axiomsClean original179_safe

theorem original180_read_bound0 (i : Fin 512) : (i.val + 10240)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original180_read_bound0

theorem original180_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original180.surfaceBody initial := by
  simp [original180,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original180,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original180_read_bound0 i).trans_le h0
    )
#axiomsClean original180_safe

theorem original181_read_bound0 (i : Fin 512) : (i.val + 10240)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original181_read_bound0

theorem original181_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_40") (initial : State α) :
    Safety.traceSafeList (model M) bounds original181.surfaceBody initial := by
  simp [original181,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original181,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original181_read_bound0 i).trans_le h0
    )
#axiomsClean original181_safe

theorem original182_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original182_read_bound0

theorem original182_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_20")
    (hw : 512≤bounds "vlerp_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original182.surfaceBody initial := by
  simp [original182,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original182,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original182_read_bound0 i).trans_le h0
    )
#axiomsClean original182_safe

theorem original183_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (hw : 512≤bounds "vmul_41") (initial : State α) :
    Safety.traceSafeList (model M) bounds original183.surfaceBody initial := by
  simp [original183,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original183,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    )
#axiomsClean original183_safe

theorem original184_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original184_read_bound0

theorem original184_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original184_read_bound1

theorem original184_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_41")
    (h1 : 512≤bounds "vto_copy_20")
    (hw : 512≤bounds "vaddcmul_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original184.surfaceBody initial := by
  simp [original184,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original184,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original184_read_bound0 i).trans_le h0
    | exact (original184_read_bound1 i).trans_le h1
    )
#axiomsClean original184_safe

theorem original185_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original185_read_bound0

theorem original185_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vaddcmul_20")
    (hw : 512≤bounds "vsqrt_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original185.surfaceBody initial := by
  simp [original185,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original185,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original185_read_bound0 i).trans_le h0
    )
#axiomsClean original185_safe

theorem original186_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original186_read_bound0

theorem original186_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vsqrt_20")
    (hw : 512≤bounds "vdiv_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original186.surfaceBody initial := by
  simp [original186,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original186,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original186_read_bound0 i).trans_le h0
    )
#axiomsClean original186_safe

theorem original187_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original187_read_bound0

theorem original187_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vdiv_20")
    (hw : 512≤bounds "vadd_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original187.surfaceBody initial := by
  simp [original187,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original187,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original187_read_bound0 i).trans_le h0
    )
#axiomsClean original187_safe

theorem original188_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original188_read_bound0

theorem original188_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original188_read_bound1

theorem original188_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original188_read_bound2

theorem original188_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vmul_40")
    (h1 : 512≤bounds "vlerp_20")
    (h2 : 512≤bounds "vadd_20")
    (hw : 512≤bounds "vaddcdiv_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds original188.surfaceBody initial := by
  simp [original188,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original188,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original188_read_bound0 i).trans_le h0
    | exact (original188_read_bound1 i).trans_le h1
    | exact (original188_read_bound2 i).trans_le h2
    )
#axiomsClean original188_safe

theorem original189_read_bound0 (i : Fin 512) : (i.val + 10752)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original189_read_bound0

theorem original189_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "vto_copy_21") (initial : State α) :
    Safety.traceSafeList (model M) bounds original189.surfaceBody initial := by
  simp [original189,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original189,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original189_read_bound0 i).trans_le h0
    )
#axiomsClean original189_safe

theorem original190_read_bound0 (i : Fin 512) : (i.val + 10752)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean original190_read_bound0

theorem original190_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "vmul_42") (initial : State α) :
    Safety.traceSafeList (model M) bounds original190.surfaceBody initial := by
  simp [original190,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original190,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original190_read_bound0 i).trans_le h0
    )
#axiomsClean original190_safe

theorem original191_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean original191_read_bound0

theorem original191_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "vto_copy_21")
    (hw : 512≤bounds "vlerp_21") (initial : State α) :
    Safety.traceSafeList (model M) bounds original191.surfaceBody initial := by
  simp [original191,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,original191,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (original191_read_bound0 i).trans_le h0
    )
#axiomsClean original191_safe

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.SourceGraph
