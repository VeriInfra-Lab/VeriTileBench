import bench.pretrain_kernels.tasks.local_adamw_multi_foreach_vs_loop.Proofs.FP.CandidateStages0
namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem candidate0_read_bound0 (i : Fin 512) : i.val<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate0_read_bound0

theorem candidate0_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate0.surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate0_read_bound0 i).trans_le h0
    )
#axiomsClean candidate0_safe

theorem candidate1_read_bound0 (i : Fin 512) : (i.val + 512)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate1_read_bound0

theorem candidate1_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_1") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate1.surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate1_read_bound0 i).trans_le h0
    )
#axiomsClean candidate1_safe

theorem candidate2_read_bound0 (i : Fin 512) : (i.val + 1024)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate2_read_bound0

theorem candidate2_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_2") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate2.surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate2_read_bound0 i).trans_le h0
    )
#axiomsClean candidate2_safe

theorem candidate3_read_bound0 (i : Fin 512) : (i.val + 1536)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate3_read_bound0

theorem candidate3_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_3") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate3.surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate3_read_bound0 i).trans_le h0
    )
#axiomsClean candidate3_safe

theorem candidate4_read_bound0 (i : Fin 512) : (i.val + 2048)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate4_read_bound0

theorem candidate4_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_4") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate4.surfaceBody initial := by
  simp [candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate4_read_bound0 i).trans_le h0
    )
#axiomsClean candidate4_safe

theorem candidate5_read_bound0 (i : Fin 512) : (i.val + 2560)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate5_read_bound0

theorem candidate5_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_5") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate5.surfaceBody initial := by
  simp [candidate5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate5_read_bound0 i).trans_le h0
    )
#axiomsClean candidate5_safe

theorem candidate6_read_bound0 (i : Fin 512) : (i.val + 3072)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate6_read_bound0

theorem candidate6_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_6") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate6.surfaceBody initial := by
  simp [candidate6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate6_read_bound0 i).trans_le h0
    )
#axiomsClean candidate6_safe

theorem candidate7_read_bound0 (i : Fin 512) : (i.val + 3584)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate7_read_bound0

theorem candidate7_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_7") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate7.surfaceBody initial := by
  simp [candidate7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate7_read_bound0 i).trans_le h0
    )
#axiomsClean candidate7_safe

theorem candidate8_read_bound0 (i : Fin 512) : (i.val + 4096)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate8_read_bound0

theorem candidate8_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_8") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate8.surfaceBody initial := by
  simp [candidate8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate8_read_bound0 i).trans_le h0
    )
#axiomsClean candidate8_safe

theorem candidate9_read_bound0 (i : Fin 512) : (i.val + 4608)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate9_read_bound0

theorem candidate9_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_9") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate9.surfaceBody initial := by
  simp [candidate9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate9_read_bound0 i).trans_le h0
    )
#axiomsClean candidate9_safe

theorem candidate10_read_bound0 (i : Fin 512) : (i.val + 5120)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate10_read_bound0

theorem candidate10_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_10") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate10.surfaceBody initial := by
  simp [candidate10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate10_read_bound0 i).trans_le h0
    )
#axiomsClean candidate10_safe

theorem candidate11_read_bound0 (i : Fin 512) : (i.val + 5632)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate11_read_bound0

theorem candidate11_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_11") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate11.surfaceBody initial := by
  simp [candidate11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate11_read_bound0 i).trans_le h0
    )
#axiomsClean candidate11_safe

theorem candidate12_read_bound0 (i : Fin 512) : (i.val + 6144)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate12_read_bound0

theorem candidate12_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_12") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate12.surfaceBody initial := by
  simp [candidate12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate12_read_bound0 i).trans_le h0
    )
#axiomsClean candidate12_safe

theorem candidate13_read_bound0 (i : Fin 512) : (i.val + 6656)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate13_read_bound0

theorem candidate13_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_13") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate13.surfaceBody initial := by
  simp [candidate13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate13_read_bound0 i).trans_le h0
    )
#axiomsClean candidate13_safe

theorem candidate14_read_bound0 (i : Fin 512) : (i.val + 7168)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate14_read_bound0

theorem candidate14_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate14.surfaceBody initial := by
  simp [candidate14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate14_read_bound0 i).trans_le h0
    )
#axiomsClean candidate14_safe

theorem candidate15_read_bound0 (i : Fin 512) : (i.val + 7680)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate15_read_bound0

theorem candidate15_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate15.surfaceBody initial := by
  simp [candidate15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate15_read_bound0 i).trans_le h0
    )
#axiomsClean candidate15_safe

theorem candidate16_read_bound0 (i : Fin 512) : (i.val + 8192)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate16_read_bound0

theorem candidate16_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate16.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate16_read_bound0 i).trans_le h0
    )
#axiomsClean candidate16_safe

theorem candidate17_read_bound0 (i : Fin 512) : (i.val + 8704)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate17_read_bound0

theorem candidate17_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate17.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate17_read_bound0 i).trans_le h0
    )
#axiomsClean candidate17_safe

theorem candidate18_read_bound0 (i : Fin 512) : (i.val + 9216)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate18_read_bound0

theorem candidate18_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate18.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate18_read_bound0 i).trans_le h0
    )
#axiomsClean candidate18_safe

theorem candidate19_read_bound0 (i : Fin 512) : (i.val + 9728)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate19_read_bound0

theorem candidate19_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate19.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate19_read_bound0 i).trans_le h0
    )
#axiomsClean candidate19_safe

theorem candidate20_read_bound0 (i : Fin 512) : (i.val + 10240)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate20_read_bound0

theorem candidate20_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate20.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate20_read_bound0 i).trans_le h0
    )
#axiomsClean candidate20_safe

theorem candidate21_read_bound0 (i : Fin 512) : (i.val + 10752)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate21_read_bound0

theorem candidate21_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_21") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate21.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate21_read_bound0 i).trans_le h0
    )
#axiomsClean candidate21_safe

theorem candidate22_read_bound0 (i : Fin 512) : (i.val + 11264)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate22_read_bound0

theorem candidate22_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_22") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate22.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate22_read_bound0 i).trans_le h0
    )
#axiomsClean candidate22_safe

theorem candidate23_read_bound0 (i : Fin 512) : (i.val + 11776)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate23_read_bound0

theorem candidate23_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_23") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate23.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate23_read_bound0 i).trans_le h0
    )
#axiomsClean candidate23_safe

theorem candidate24_read_bound0 (i : Fin 512) : (i.val + 12288)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate24_read_bound0

theorem candidate24_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_24") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate24.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate24_read_bound0 i).trans_le h0
    )
#axiomsClean candidate24_safe

theorem candidate25_read_bound0 (i : Fin 512) : (i.val + 12800)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate25_read_bound0

theorem candidate25_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_25") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate25.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate25_read_bound0 i).trans_le h0
    )
#axiomsClean candidate25_safe

theorem candidate26_read_bound0 (i : Fin 512) : (i.val + 13312)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate26_read_bound0

theorem candidate26_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_26") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate26.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate26_read_bound0 i).trans_le h0
    )
#axiomsClean candidate26_safe

theorem candidate27_read_bound0 (i : Fin 512) : (i.val + 13824)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate27_read_bound0

theorem candidate27_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_27") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate27.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate27_read_bound0 i).trans_le h0
    )
#axiomsClean candidate27_safe

theorem candidate28_read_bound0 (i : Fin 512) : (i.val + 14336)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate28_read_bound0

theorem candidate28_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_28") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate28.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate28_read_bound0 i).trans_le h0
    )
#axiomsClean candidate28_safe

theorem candidate29_read_bound0 (i : Fin 512) : (i.val + 14848)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate29_read_bound0

theorem candidate29_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_29") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate29.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate29_read_bound0 i).trans_le h0
    )
#axiomsClean candidate29_safe

theorem candidate30_read_bound0 (i : Fin 512) : (i.val + 15360)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate30_read_bound0

theorem candidate30_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_30") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate30.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate30_read_bound0 i).trans_le h0
    )
#axiomsClean candidate30_safe

theorem candidate31_read_bound0 (i : Fin 512) : (i.val + 15872)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate31_read_bound0

theorem candidate31_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "input0")
    (hw : 512≤bounds "candidate_vto_copy_31") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate31.surfaceBody initial := by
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
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate31_read_bound0 i).trans_le h0
    )
#axiomsClean candidate31_safe

theorem candidate32_read_bound0 (i : Fin 512) : i.val<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate32_read_bound0

theorem candidate32_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate32.surfaceBody initial := by
  simp [candidate32,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate32,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate32_read_bound0 i).trans_le h0
    )
#axiomsClean candidate32_safe

theorem candidate33_read_bound0 (i : Fin 512) : (i.val + 512)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate33_read_bound0

theorem candidate33_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_1") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate33.surfaceBody initial := by
  simp [candidate33,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate33,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate33_read_bound0 i).trans_le h0
    )
#axiomsClean candidate33_safe

theorem candidate34_read_bound0 (i : Fin 512) : (i.val + 1024)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate34_read_bound0

theorem candidate34_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_2") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate34.surfaceBody initial := by
  simp [candidate34,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate34,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate34_read_bound0 i).trans_le h0
    )
#axiomsClean candidate34_safe

theorem candidate35_read_bound0 (i : Fin 512) : (i.val + 1536)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate35_read_bound0

theorem candidate35_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_3") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate35.surfaceBody initial := by
  simp [candidate35,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate35,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate35_read_bound0 i).trans_le h0
    )
#axiomsClean candidate35_safe

theorem candidate36_read_bound0 (i : Fin 512) : (i.val + 2048)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate36_read_bound0

theorem candidate36_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_4") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate36.surfaceBody initial := by
  simp [candidate36,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate36,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate36_read_bound0 i).trans_le h0
    )
#axiomsClean candidate36_safe

theorem candidate37_read_bound0 (i : Fin 512) : (i.val + 2560)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate37_read_bound0

theorem candidate37_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_5") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate37.surfaceBody initial := by
  simp [candidate37,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate37,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate37_read_bound0 i).trans_le h0
    )
#axiomsClean candidate37_safe

theorem candidate38_read_bound0 (i : Fin 512) : (i.val + 3072)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate38_read_bound0

theorem candidate38_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_6") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate38.surfaceBody initial := by
  simp [candidate38,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate38,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate38_read_bound0 i).trans_le h0
    )
#axiomsClean candidate38_safe

theorem candidate39_read_bound0 (i : Fin 512) : (i.val + 3584)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate39_read_bound0

theorem candidate39_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_7") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate39.surfaceBody initial := by
  simp [candidate39,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate39,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate39_read_bound0 i).trans_le h0
    )
#axiomsClean candidate39_safe

theorem candidate40_read_bound0 (i : Fin 512) : (i.val + 4096)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate40_read_bound0

theorem candidate40_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_8") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate40.surfaceBody initial := by
  simp [candidate40,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate40,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate40_read_bound0 i).trans_le h0
    )
#axiomsClean candidate40_safe

theorem candidate41_read_bound0 (i : Fin 512) : (i.val + 4608)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate41_read_bound0

theorem candidate41_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_9") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate41.surfaceBody initial := by
  simp [candidate41,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate41,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate41_read_bound0 i).trans_le h0
    )
#axiomsClean candidate41_safe

theorem candidate42_read_bound0 (i : Fin 512) : (i.val + 5120)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate42_read_bound0

theorem candidate42_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_10") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate42.surfaceBody initial := by
  simp [candidate42,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate42,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate42_read_bound0 i).trans_le h0
    )
#axiomsClean candidate42_safe

theorem candidate43_read_bound0 (i : Fin 512) : (i.val + 5632)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate43_read_bound0

theorem candidate43_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_11") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate43.surfaceBody initial := by
  simp [candidate43,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate43,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate43_read_bound0 i).trans_le h0
    )
#axiomsClean candidate43_safe

theorem candidate44_read_bound0 (i : Fin 512) : (i.val + 6144)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate44_read_bound0

theorem candidate44_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_12") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate44.surfaceBody initial := by
  simp [candidate44,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate44,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate44_read_bound0 i).trans_le h0
    )
#axiomsClean candidate44_safe

theorem candidate45_read_bound0 (i : Fin 512) : (i.val + 6656)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate45_read_bound0

theorem candidate45_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_13") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate45.surfaceBody initial := by
  simp [candidate45,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate45,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate45_read_bound0 i).trans_le h0
    )
#axiomsClean candidate45_safe

theorem candidate46_read_bound0 (i : Fin 512) : (i.val + 7168)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate46_read_bound0

theorem candidate46_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate46.surfaceBody initial := by
  simp [candidate46,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate46,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate46_read_bound0 i).trans_le h0
    )
#axiomsClean candidate46_safe

theorem candidate47_read_bound0 (i : Fin 512) : (i.val + 7680)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate47_read_bound0

theorem candidate47_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate47.surfaceBody initial := by
  simp [candidate47,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate47,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate47_read_bound0 i).trans_le h0
    )
#axiomsClean candidate47_safe

theorem candidate48_read_bound0 (i : Fin 512) : (i.val + 8192)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate48_read_bound0

theorem candidate48_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate48.surfaceBody initial := by
  simp [candidate48,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate48,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate48_read_bound0 i).trans_le h0
    )
#axiomsClean candidate48_safe

theorem candidate49_read_bound0 (i : Fin 512) : (i.val + 8704)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate49_read_bound0

theorem candidate49_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate49.surfaceBody initial := by
  simp [candidate49,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate49,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate49_read_bound0 i).trans_le h0
    )
#axiomsClean candidate49_safe

theorem candidate50_read_bound0 (i : Fin 512) : (i.val + 9216)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate50_read_bound0

theorem candidate50_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate50.surfaceBody initial := by
  simp [candidate50,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate50,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate50_read_bound0 i).trans_le h0
    )
#axiomsClean candidate50_safe

theorem candidate51_read_bound0 (i : Fin 512) : (i.val + 9728)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate51_read_bound0

theorem candidate51_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate51.surfaceBody initial := by
  simp [candidate51,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate51,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate51_read_bound0 i).trans_le h0
    )
#axiomsClean candidate51_safe

theorem candidate52_read_bound0 (i : Fin 512) : (i.val + 10240)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate52_read_bound0

theorem candidate52_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate52.surfaceBody initial := by
  simp [candidate52,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate52,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate52_read_bound0 i).trans_le h0
    )
#axiomsClean candidate52_safe

theorem candidate53_read_bound0 (i : Fin 512) : (i.val + 10752)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate53_read_bound0

theorem candidate53_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_21") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate53.surfaceBody initial := by
  simp [candidate53,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate53,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate53_read_bound0 i).trans_le h0
    )
#axiomsClean candidate53_safe

theorem candidate54_read_bound0 (i : Fin 512) : (i.val + 11264)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate54_read_bound0

theorem candidate54_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_22") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate54.surfaceBody initial := by
  simp [candidate54,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate54,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate54_read_bound0 i).trans_le h0
    )
#axiomsClean candidate54_safe

theorem candidate55_read_bound0 (i : Fin 512) : (i.val + 11776)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate55_read_bound0

theorem candidate55_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_23") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate55.surfaceBody initial := by
  simp [candidate55,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate55,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate55_read_bound0 i).trans_le h0
    )
#axiomsClean candidate55_safe

theorem candidate56_read_bound0 (i : Fin 512) : (i.val + 12288)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate56_read_bound0

theorem candidate56_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_24") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate56.surfaceBody initial := by
  simp [candidate56,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate56,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate56_read_bound0 i).trans_le h0
    )
#axiomsClean candidate56_safe

theorem candidate57_read_bound0 (i : Fin 512) : (i.val + 12800)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate57_read_bound0

theorem candidate57_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_25") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate57.surfaceBody initial := by
  simp [candidate57,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate57,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate57_read_bound0 i).trans_le h0
    )
#axiomsClean candidate57_safe

theorem candidate58_read_bound0 (i : Fin 512) : (i.val + 13312)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate58_read_bound0

theorem candidate58_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_26") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate58.surfaceBody initial := by
  simp [candidate58,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate58,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate58_read_bound0 i).trans_le h0
    )
#axiomsClean candidate58_safe

theorem candidate59_read_bound0 (i : Fin 512) : (i.val + 13824)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate59_read_bound0

theorem candidate59_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_27") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate59.surfaceBody initial := by
  simp [candidate59,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate59,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate59_read_bound0 i).trans_le h0
    )
#axiomsClean candidate59_safe

theorem candidate60_read_bound0 (i : Fin 512) : (i.val + 14336)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate60_read_bound0

theorem candidate60_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_28") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate60.surfaceBody initial := by
  simp [candidate60,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate60,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate60_read_bound0 i).trans_le h0
    )
#axiomsClean candidate60_safe

theorem candidate61_read_bound0 (i : Fin 512) : (i.val + 14848)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate61_read_bound0

theorem candidate61_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_29") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate61.surfaceBody initial := by
  simp [candidate61,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate61,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate61_read_bound0 i).trans_le h0
    )
#axiomsClean candidate61_safe

theorem candidate62_read_bound0 (i : Fin 512) : (i.val + 15360)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate62_read_bound0

theorem candidate62_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_30") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate62.surfaceBody initial := by
  simp [candidate62,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate62,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate62_read_bound0 i).trans_le h0
    )
#axiomsClean candidate62_safe

theorem candidate63_read_bound0 (i : Fin 512) : (i.val + 15872)<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate63_read_bound0

theorem candidate63_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "parameter0")
    (hw : 512≤bounds "candidate_vmul_31") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate63.surfaceBody initial := by
  simp [candidate63,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate63,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate63_read_bound0 i).trans_le h0
    )
#axiomsClean candidate63_safe

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.SourceGraph
