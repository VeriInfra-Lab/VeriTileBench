import bench.pretrain_kernels.tasks.local_adamw_multi_foreach_vs_loop.Proofs.FP.CandidateStages4
namespace VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem candidate256_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate256_read_bound0

theorem candidate256_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate256_read_bound1

theorem candidate256_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate256_read_bound2

theorem candidate256_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul")
    (h1 : 512≤bounds "candidate_vlerp")
    (h2 : 512≤bounds "candidate_vadd")
    (hw : 512≤bounds "candidate_vaddcdiv") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate256.surfaceBody initial := by
  simp [candidate256,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate256,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate256_read_bound0 i).trans_le h0
    | exact (candidate256_read_bound1 i).trans_le h1
    | exact (candidate256_read_bound2 i).trans_le h2
    )
#axiomsClean candidate256_safe

theorem candidate257_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate257_read_bound0

theorem candidate257_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate257_read_bound1

theorem candidate257_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate257_read_bound2

theorem candidate257_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_1")
    (h1 : 512≤bounds "candidate_vlerp_1")
    (h2 : 512≤bounds "candidate_vadd_1")
    (hw : 512≤bounds "candidate_vaddcdiv_1") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate257.surfaceBody initial := by
  simp [candidate257,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate257,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate257_read_bound0 i).trans_le h0
    | exact (candidate257_read_bound1 i).trans_le h1
    | exact (candidate257_read_bound2 i).trans_le h2
    )
#axiomsClean candidate257_safe

theorem candidate258_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate258_read_bound0

theorem candidate258_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate258_read_bound1

theorem candidate258_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate258_read_bound2

theorem candidate258_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_2")
    (h1 : 512≤bounds "candidate_vlerp_2")
    (h2 : 512≤bounds "candidate_vadd_2")
    (hw : 512≤bounds "candidate_vaddcdiv_2") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate258.surfaceBody initial := by
  simp [candidate258,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate258,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate258_read_bound0 i).trans_le h0
    | exact (candidate258_read_bound1 i).trans_le h1
    | exact (candidate258_read_bound2 i).trans_le h2
    )
#axiomsClean candidate258_safe

theorem candidate259_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate259_read_bound0

theorem candidate259_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate259_read_bound1

theorem candidate259_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate259_read_bound2

theorem candidate259_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_3")
    (h1 : 512≤bounds "candidate_vlerp_3")
    (h2 : 512≤bounds "candidate_vadd_3")
    (hw : 512≤bounds "candidate_vaddcdiv_3") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate259.surfaceBody initial := by
  simp [candidate259,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate259,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate259_read_bound0 i).trans_le h0
    | exact (candidate259_read_bound1 i).trans_le h1
    | exact (candidate259_read_bound2 i).trans_le h2
    )
#axiomsClean candidate259_safe

theorem candidate260_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate260_read_bound0

theorem candidate260_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate260_read_bound1

theorem candidate260_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate260_read_bound2

theorem candidate260_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_4")
    (h1 : 512≤bounds "candidate_vlerp_4")
    (h2 : 512≤bounds "candidate_vadd_4")
    (hw : 512≤bounds "candidate_vaddcdiv_4") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate260.surfaceBody initial := by
  simp [candidate260,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate260,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate260_read_bound0 i).trans_le h0
    | exact (candidate260_read_bound1 i).trans_le h1
    | exact (candidate260_read_bound2 i).trans_le h2
    )
#axiomsClean candidate260_safe

theorem candidate261_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate261_read_bound0

theorem candidate261_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate261_read_bound1

theorem candidate261_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate261_read_bound2

theorem candidate261_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_5")
    (h1 : 512≤bounds "candidate_vlerp_5")
    (h2 : 512≤bounds "candidate_vadd_5")
    (hw : 512≤bounds "candidate_vaddcdiv_5") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate261.surfaceBody initial := by
  simp [candidate261,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate261,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate261_read_bound0 i).trans_le h0
    | exact (candidate261_read_bound1 i).trans_le h1
    | exact (candidate261_read_bound2 i).trans_le h2
    )
#axiomsClean candidate261_safe

theorem candidate262_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate262_read_bound0

theorem candidate262_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate262_read_bound1

theorem candidate262_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate262_read_bound2

theorem candidate262_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_6")
    (h1 : 512≤bounds "candidate_vlerp_6")
    (h2 : 512≤bounds "candidate_vadd_6")
    (hw : 512≤bounds "candidate_vaddcdiv_6") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate262.surfaceBody initial := by
  simp [candidate262,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate262,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate262_read_bound0 i).trans_le h0
    | exact (candidate262_read_bound1 i).trans_le h1
    | exact (candidate262_read_bound2 i).trans_le h2
    )
#axiomsClean candidate262_safe

theorem candidate263_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate263_read_bound0

theorem candidate263_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate263_read_bound1

theorem candidate263_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate263_read_bound2

theorem candidate263_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_7")
    (h1 : 512≤bounds "candidate_vlerp_7")
    (h2 : 512≤bounds "candidate_vadd_7")
    (hw : 512≤bounds "candidate_vaddcdiv_7") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate263.surfaceBody initial := by
  simp [candidate263,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate263,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate263_read_bound0 i).trans_le h0
    | exact (candidate263_read_bound1 i).trans_le h1
    | exact (candidate263_read_bound2 i).trans_le h2
    )
#axiomsClean candidate263_safe

theorem candidate264_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate264_read_bound0

theorem candidate264_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate264_read_bound1

theorem candidate264_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate264_read_bound2

theorem candidate264_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_8")
    (h1 : 512≤bounds "candidate_vlerp_8")
    (h2 : 512≤bounds "candidate_vadd_8")
    (hw : 512≤bounds "candidate_vaddcdiv_8") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate264.surfaceBody initial := by
  simp [candidate264,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate264,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate264_read_bound0 i).trans_le h0
    | exact (candidate264_read_bound1 i).trans_le h1
    | exact (candidate264_read_bound2 i).trans_le h2
    )
#axiomsClean candidate264_safe

theorem candidate265_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate265_read_bound0

theorem candidate265_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate265_read_bound1

theorem candidate265_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate265_read_bound2

theorem candidate265_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_9")
    (h1 : 512≤bounds "candidate_vlerp_9")
    (h2 : 512≤bounds "candidate_vadd_9")
    (hw : 512≤bounds "candidate_vaddcdiv_9") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate265.surfaceBody initial := by
  simp [candidate265,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate265,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate265_read_bound0 i).trans_le h0
    | exact (candidate265_read_bound1 i).trans_le h1
    | exact (candidate265_read_bound2 i).trans_le h2
    )
#axiomsClean candidate265_safe

theorem candidate266_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate266_read_bound0

theorem candidate266_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate266_read_bound1

theorem candidate266_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate266_read_bound2

theorem candidate266_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_10")
    (h1 : 512≤bounds "candidate_vlerp_10")
    (h2 : 512≤bounds "candidate_vadd_10")
    (hw : 512≤bounds "candidate_vaddcdiv_10") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate266.surfaceBody initial := by
  simp [candidate266,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate266,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate266_read_bound0 i).trans_le h0
    | exact (candidate266_read_bound1 i).trans_le h1
    | exact (candidate266_read_bound2 i).trans_le h2
    )
#axiomsClean candidate266_safe

theorem candidate267_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate267_read_bound0

theorem candidate267_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate267_read_bound1

theorem candidate267_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate267_read_bound2

theorem candidate267_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_11")
    (h1 : 512≤bounds "candidate_vlerp_11")
    (h2 : 512≤bounds "candidate_vadd_11")
    (hw : 512≤bounds "candidate_vaddcdiv_11") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate267.surfaceBody initial := by
  simp [candidate267,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate267,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate267_read_bound0 i).trans_le h0
    | exact (candidate267_read_bound1 i).trans_le h1
    | exact (candidate267_read_bound2 i).trans_le h2
    )
#axiomsClean candidate267_safe

theorem candidate268_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate268_read_bound0

theorem candidate268_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate268_read_bound1

theorem candidate268_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate268_read_bound2

theorem candidate268_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_12")
    (h1 : 512≤bounds "candidate_vlerp_12")
    (h2 : 512≤bounds "candidate_vadd_12")
    (hw : 512≤bounds "candidate_vaddcdiv_12") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate268.surfaceBody initial := by
  simp [candidate268,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate268,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate268_read_bound0 i).trans_le h0
    | exact (candidate268_read_bound1 i).trans_le h1
    | exact (candidate268_read_bound2 i).trans_le h2
    )
#axiomsClean candidate268_safe

theorem candidate269_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate269_read_bound0

theorem candidate269_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate269_read_bound1

theorem candidate269_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate269_read_bound2

theorem candidate269_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_13")
    (h1 : 512≤bounds "candidate_vlerp_13")
    (h2 : 512≤bounds "candidate_vadd_13")
    (hw : 512≤bounds "candidate_vaddcdiv_13") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate269.surfaceBody initial := by
  simp [candidate269,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate269,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate269_read_bound0 i).trans_le h0
    | exact (candidate269_read_bound1 i).trans_le h1
    | exact (candidate269_read_bound2 i).trans_le h2
    )
#axiomsClean candidate269_safe

theorem candidate270_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate270_read_bound0

theorem candidate270_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate270_read_bound1

theorem candidate270_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate270_read_bound2

theorem candidate270_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_14")
    (h1 : 512≤bounds "candidate_vlerp_14")
    (h2 : 512≤bounds "candidate_vadd_14")
    (hw : 512≤bounds "candidate_vaddcdiv_14") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate270.surfaceBody initial := by
  simp [candidate270,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate270,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate270_read_bound0 i).trans_le h0
    | exact (candidate270_read_bound1 i).trans_le h1
    | exact (candidate270_read_bound2 i).trans_le h2
    )
#axiomsClean candidate270_safe

theorem candidate271_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate271_read_bound0

theorem candidate271_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate271_read_bound1

theorem candidate271_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate271_read_bound2

theorem candidate271_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_15")
    (h1 : 512≤bounds "candidate_vlerp_15")
    (h2 : 512≤bounds "candidate_vadd_15")
    (hw : 512≤bounds "candidate_vaddcdiv_15") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate271.surfaceBody initial := by
  simp [candidate271,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate271,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate271_read_bound0 i).trans_le h0
    | exact (candidate271_read_bound1 i).trans_le h1
    | exact (candidate271_read_bound2 i).trans_le h2
    )
#axiomsClean candidate271_safe

theorem candidate272_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate272_read_bound0

theorem candidate272_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate272_read_bound1

theorem candidate272_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate272_read_bound2

theorem candidate272_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_16")
    (h1 : 512≤bounds "candidate_vlerp_16")
    (h2 : 512≤bounds "candidate_vadd_16")
    (hw : 512≤bounds "candidate_vaddcdiv_16") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate272.surfaceBody initial := by
  simp [candidate272,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate272,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate272_read_bound0 i).trans_le h0
    | exact (candidate272_read_bound1 i).trans_le h1
    | exact (candidate272_read_bound2 i).trans_le h2
    )
#axiomsClean candidate272_safe

theorem candidate273_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate273_read_bound0

theorem candidate273_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate273_read_bound1

theorem candidate273_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate273_read_bound2

theorem candidate273_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_17")
    (h1 : 512≤bounds "candidate_vlerp_17")
    (h2 : 512≤bounds "candidate_vadd_17")
    (hw : 512≤bounds "candidate_vaddcdiv_17") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate273.surfaceBody initial := by
  simp [candidate273,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate273,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate273_read_bound0 i).trans_le h0
    | exact (candidate273_read_bound1 i).trans_le h1
    | exact (candidate273_read_bound2 i).trans_le h2
    )
#axiomsClean candidate273_safe

theorem candidate274_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate274_read_bound0

theorem candidate274_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate274_read_bound1

theorem candidate274_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate274_read_bound2

theorem candidate274_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_18")
    (h1 : 512≤bounds "candidate_vlerp_18")
    (h2 : 512≤bounds "candidate_vadd_18")
    (hw : 512≤bounds "candidate_vaddcdiv_18") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate274.surfaceBody initial := by
  simp [candidate274,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate274,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate274_read_bound0 i).trans_le h0
    | exact (candidate274_read_bound1 i).trans_le h1
    | exact (candidate274_read_bound2 i).trans_le h2
    )
#axiomsClean candidate274_safe

theorem candidate275_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate275_read_bound0

theorem candidate275_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate275_read_bound1

theorem candidate275_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate275_read_bound2

theorem candidate275_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_19")
    (h1 : 512≤bounds "candidate_vlerp_19")
    (h2 : 512≤bounds "candidate_vadd_19")
    (hw : 512≤bounds "candidate_vaddcdiv_19") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate275.surfaceBody initial := by
  simp [candidate275,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate275,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate275_read_bound0 i).trans_le h0
    | exact (candidate275_read_bound1 i).trans_le h1
    | exact (candidate275_read_bound2 i).trans_le h2
    )
#axiomsClean candidate275_safe

theorem candidate276_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate276_read_bound0

theorem candidate276_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate276_read_bound1

theorem candidate276_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate276_read_bound2

theorem candidate276_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_20")
    (h1 : 512≤bounds "candidate_vlerp_20")
    (h2 : 512≤bounds "candidate_vadd_20")
    (hw : 512≤bounds "candidate_vaddcdiv_20") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate276.surfaceBody initial := by
  simp [candidate276,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate276,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate276_read_bound0 i).trans_le h0
    | exact (candidate276_read_bound1 i).trans_le h1
    | exact (candidate276_read_bound2 i).trans_le h2
    )
#axiomsClean candidate276_safe

theorem candidate277_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate277_read_bound0

theorem candidate277_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate277_read_bound1

theorem candidate277_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate277_read_bound2

theorem candidate277_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_21")
    (h1 : 512≤bounds "candidate_vlerp_21")
    (h2 : 512≤bounds "candidate_vadd_21")
    (hw : 512≤bounds "candidate_vaddcdiv_21") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate277.surfaceBody initial := by
  simp [candidate277,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate277,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate277_read_bound0 i).trans_le h0
    | exact (candidate277_read_bound1 i).trans_le h1
    | exact (candidate277_read_bound2 i).trans_le h2
    )
#axiomsClean candidate277_safe

theorem candidate278_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate278_read_bound0

theorem candidate278_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate278_read_bound1

theorem candidate278_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate278_read_bound2

theorem candidate278_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_22")
    (h1 : 512≤bounds "candidate_vlerp_22")
    (h2 : 512≤bounds "candidate_vadd_22")
    (hw : 512≤bounds "candidate_vaddcdiv_22") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate278.surfaceBody initial := by
  simp [candidate278,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate278,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate278_read_bound0 i).trans_le h0
    | exact (candidate278_read_bound1 i).trans_le h1
    | exact (candidate278_read_bound2 i).trans_le h2
    )
#axiomsClean candidate278_safe

theorem candidate279_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate279_read_bound0

theorem candidate279_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate279_read_bound1

theorem candidate279_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate279_read_bound2

theorem candidate279_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_23")
    (h1 : 512≤bounds "candidate_vlerp_23")
    (h2 : 512≤bounds "candidate_vadd_23")
    (hw : 512≤bounds "candidate_vaddcdiv_23") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate279.surfaceBody initial := by
  simp [candidate279,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate279,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate279_read_bound0 i).trans_le h0
    | exact (candidate279_read_bound1 i).trans_le h1
    | exact (candidate279_read_bound2 i).trans_le h2
    )
#axiomsClean candidate279_safe

theorem candidate280_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate280_read_bound0

theorem candidate280_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate280_read_bound1

theorem candidate280_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate280_read_bound2

theorem candidate280_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_24")
    (h1 : 512≤bounds "candidate_vlerp_24")
    (h2 : 512≤bounds "candidate_vadd_24")
    (hw : 512≤bounds "candidate_vaddcdiv_24") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate280.surfaceBody initial := by
  simp [candidate280,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate280,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate280_read_bound0 i).trans_le h0
    | exact (candidate280_read_bound1 i).trans_le h1
    | exact (candidate280_read_bound2 i).trans_le h2
    )
#axiomsClean candidate280_safe

theorem candidate281_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate281_read_bound0

theorem candidate281_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate281_read_bound1

theorem candidate281_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate281_read_bound2

theorem candidate281_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_25")
    (h1 : 512≤bounds "candidate_vlerp_25")
    (h2 : 512≤bounds "candidate_vadd_25")
    (hw : 512≤bounds "candidate_vaddcdiv_25") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate281.surfaceBody initial := by
  simp [candidate281,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate281,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate281_read_bound0 i).trans_le h0
    | exact (candidate281_read_bound1 i).trans_le h1
    | exact (candidate281_read_bound2 i).trans_le h2
    )
#axiomsClean candidate281_safe

theorem candidate282_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate282_read_bound0

theorem candidate282_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate282_read_bound1

theorem candidate282_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate282_read_bound2

theorem candidate282_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_26")
    (h1 : 512≤bounds "candidate_vlerp_26")
    (h2 : 512≤bounds "candidate_vadd_26")
    (hw : 512≤bounds "candidate_vaddcdiv_26") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate282.surfaceBody initial := by
  simp [candidate282,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate282,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate282_read_bound0 i).trans_le h0
    | exact (candidate282_read_bound1 i).trans_le h1
    | exact (candidate282_read_bound2 i).trans_le h2
    )
#axiomsClean candidate282_safe

theorem candidate283_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate283_read_bound0

theorem candidate283_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate283_read_bound1

theorem candidate283_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate283_read_bound2

theorem candidate283_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_27")
    (h1 : 512≤bounds "candidate_vlerp_27")
    (h2 : 512≤bounds "candidate_vadd_27")
    (hw : 512≤bounds "candidate_vaddcdiv_27") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate283.surfaceBody initial := by
  simp [candidate283,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate283,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate283_read_bound0 i).trans_le h0
    | exact (candidate283_read_bound1 i).trans_le h1
    | exact (candidate283_read_bound2 i).trans_le h2
    )
#axiomsClean candidate283_safe

theorem candidate284_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate284_read_bound0

theorem candidate284_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate284_read_bound1

theorem candidate284_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate284_read_bound2

theorem candidate284_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_28")
    (h1 : 512≤bounds "candidate_vlerp_28")
    (h2 : 512≤bounds "candidate_vadd_28")
    (hw : 512≤bounds "candidate_vaddcdiv_28") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate284.surfaceBody initial := by
  simp [candidate284,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate284,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate284_read_bound0 i).trans_le h0
    | exact (candidate284_read_bound1 i).trans_le h1
    | exact (candidate284_read_bound2 i).trans_le h2
    )
#axiomsClean candidate284_safe

theorem candidate285_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate285_read_bound0

theorem candidate285_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate285_read_bound1

theorem candidate285_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate285_read_bound2

theorem candidate285_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_29")
    (h1 : 512≤bounds "candidate_vlerp_29")
    (h2 : 512≤bounds "candidate_vadd_29")
    (hw : 512≤bounds "candidate_vaddcdiv_29") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate285.surfaceBody initial := by
  simp [candidate285,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate285,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate285_read_bound0 i).trans_le h0
    | exact (candidate285_read_bound1 i).trans_le h1
    | exact (candidate285_read_bound2 i).trans_le h2
    )
#axiomsClean candidate285_safe

theorem candidate286_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate286_read_bound0

theorem candidate286_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate286_read_bound1

theorem candidate286_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate286_read_bound2

theorem candidate286_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_30")
    (h1 : 512≤bounds "candidate_vlerp_30")
    (h2 : 512≤bounds "candidate_vadd_30")
    (hw : 512≤bounds "candidate_vaddcdiv_30") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate286.surfaceBody initial := by
  simp [candidate286,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate286,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate286_read_bound0 i).trans_le h0
    | exact (candidate286_read_bound1 i).trans_le h1
    | exact (candidate286_read_bound2 i).trans_le h2
    )
#axiomsClean candidate286_safe

theorem candidate287_read_bound0 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate287_read_bound0

theorem candidate287_read_bound1 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate287_read_bound1

theorem candidate287_read_bound2 (i : Fin 512) : i.val<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate287_read_bound2

theorem candidate287_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vmul_31")
    (h1 : 512≤bounds "candidate_vlerp_31")
    (h2 : 512≤bounds "candidate_vadd_31")
    (hw : 512≤bounds "candidate_vaddcdiv_31") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate287.surfaceBody initial := by
  simp [candidate287,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate287,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate287_read_bound0 i).trans_le h0
    | exact (candidate287_read_bound1 i).trans_le h1
    | exact (candidate287_read_bound2 i).trans_le h2
    )
#axiomsClean candidate287_safe

theorem candidate288_read_bound0 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound0

theorem candidate288_read_bound1 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound1

theorem candidate288_read_bound2 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound2

theorem candidate288_read_bound3 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound3

theorem candidate288_read_bound4 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound4

theorem candidate288_read_bound5 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound5

theorem candidate288_read_bound6 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound6

theorem candidate288_read_bound7 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound7

theorem candidate288_read_bound8 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound8

theorem candidate288_read_bound9 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound9

theorem candidate288_read_bound10 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound10

theorem candidate288_read_bound11 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound11

theorem candidate288_read_bound12 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound12

theorem candidate288_read_bound13 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound13

theorem candidate288_read_bound14 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound14

theorem candidate288_read_bound15 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound15

theorem candidate288_read_bound16 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound16

theorem candidate288_read_bound17 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound17

theorem candidate288_read_bound18 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound18

theorem candidate288_read_bound19 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound19

theorem candidate288_read_bound20 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound20

theorem candidate288_read_bound21 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound21

theorem candidate288_read_bound22 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound22

theorem candidate288_read_bound23 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound23

theorem candidate288_read_bound24 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound24

theorem candidate288_read_bound25 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound25

theorem candidate288_read_bound26 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound26

theorem candidate288_read_bound27 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound27

theorem candidate288_read_bound28 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound28

theorem candidate288_read_bound29 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound29

theorem candidate288_read_bound30 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound30

theorem candidate288_read_bound31 (i : Fin 16384) : (i.val % 512)<512 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate288_read_bound31

theorem candidate288_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 512≤bounds "candidate_vaddcdiv")
    (h1 : 512≤bounds "candidate_vaddcdiv_1")
    (h2 : 512≤bounds "candidate_vaddcdiv_2")
    (h3 : 512≤bounds "candidate_vaddcdiv_3")
    (h4 : 512≤bounds "candidate_vaddcdiv_4")
    (h5 : 512≤bounds "candidate_vaddcdiv_5")
    (h6 : 512≤bounds "candidate_vaddcdiv_6")
    (h7 : 512≤bounds "candidate_vaddcdiv_7")
    (h8 : 512≤bounds "candidate_vaddcdiv_8")
    (h9 : 512≤bounds "candidate_vaddcdiv_9")
    (h10 : 512≤bounds "candidate_vaddcdiv_10")
    (h11 : 512≤bounds "candidate_vaddcdiv_11")
    (h12 : 512≤bounds "candidate_vaddcdiv_12")
    (h13 : 512≤bounds "candidate_vaddcdiv_13")
    (h14 : 512≤bounds "candidate_vaddcdiv_14")
    (h15 : 512≤bounds "candidate_vaddcdiv_15")
    (h16 : 512≤bounds "candidate_vaddcdiv_16")
    (h17 : 512≤bounds "candidate_vaddcdiv_17")
    (h18 : 512≤bounds "candidate_vaddcdiv_18")
    (h19 : 512≤bounds "candidate_vaddcdiv_19")
    (h20 : 512≤bounds "candidate_vaddcdiv_20")
    (h21 : 512≤bounds "candidate_vaddcdiv_21")
    (h22 : 512≤bounds "candidate_vaddcdiv_22")
    (h23 : 512≤bounds "candidate_vaddcdiv_23")
    (h24 : 512≤bounds "candidate_vaddcdiv_24")
    (h25 : 512≤bounds "candidate_vaddcdiv_25")
    (h26 : 512≤bounds "candidate_vaddcdiv_26")
    (h27 : 512≤bounds "candidate_vaddcdiv_27")
    (h28 : 512≤bounds "candidate_vaddcdiv_28")
    (h29 : 512≤bounds "candidate_vaddcdiv_29")
    (h30 : 512≤bounds "candidate_vaddcdiv_30")
    (h31 : 512≤bounds "candidate_vaddcdiv_31")
    (hw : 16384≤bounds "candidate_vstack") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate288.surfaceBody initial := by
  simp [candidate288,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate288,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate288_read_bound0 i).trans_le h0
    | exact (candidate288_read_bound1 i).trans_le h1
    | exact (candidate288_read_bound2 i).trans_le h2
    | exact (candidate288_read_bound3 i).trans_le h3
    | exact (candidate288_read_bound4 i).trans_le h4
    | exact (candidate288_read_bound5 i).trans_le h5
    | exact (candidate288_read_bound6 i).trans_le h6
    | exact (candidate288_read_bound7 i).trans_le h7
    | exact (candidate288_read_bound8 i).trans_le h8
    | exact (candidate288_read_bound9 i).trans_le h9
    | exact (candidate288_read_bound10 i).trans_le h10
    | exact (candidate288_read_bound11 i).trans_le h11
    | exact (candidate288_read_bound12 i).trans_le h12
    | exact (candidate288_read_bound13 i).trans_le h13
    | exact (candidate288_read_bound14 i).trans_le h14
    | exact (candidate288_read_bound15 i).trans_le h15
    | exact (candidate288_read_bound16 i).trans_le h16
    | exact (candidate288_read_bound17 i).trans_le h17
    | exact (candidate288_read_bound18 i).trans_le h18
    | exact (candidate288_read_bound19 i).trans_le h19
    | exact (candidate288_read_bound20 i).trans_le h20
    | exact (candidate288_read_bound21 i).trans_le h21
    | exact (candidate288_read_bound22 i).trans_le h22
    | exact (candidate288_read_bound23 i).trans_le h23
    | exact (candidate288_read_bound24 i).trans_le h24
    | exact (candidate288_read_bound25 i).trans_le h25
    | exact (candidate288_read_bound26 i).trans_le h26
    | exact (candidate288_read_bound27 i).trans_le h27
    | exact (candidate288_read_bound28 i).trans_le h28
    | exact (candidate288_read_bound29 i).trans_le h29
    | exact (candidate288_read_bound30 i).trans_le h30
    | exact (candidate288_read_bound31 i).trans_le h31
    )
#axiomsClean candidate288_safe

theorem candidate289_read_bound0 (i : Fin 16384) : ((((i.val / 512) % 32) * 512) + (i.val % 512))<16384 := by
  have hi:=i.isLt
  omega
#axiomsClean candidate289_read_bound0

theorem candidate289_safe {α : Type} [Inhabited α] (M : Algebra α) (bounds : RegionName → Nat)
    (h0 : 16384≤bounds "candidate_vstack")
    (hw : 16384≤bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds candidate289.surfaceBody initial := by
  simp [candidate289,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeOp.eq_def,candidate289,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals try dsimp only [State.setReg,Option.bind]
  all_goals try simp
  all_goals first | exact True.intro | (intro i; first
    | exact i.isLt.trans_le hw
    | exact (candidate289_read_bound0 i).trans_le h0
    )
#axiomsClean candidate289_safe

end
end VeriTile.Bench.PretrainKernels.local_adamw_multi_foreach_vs_loop.SourceGraph
