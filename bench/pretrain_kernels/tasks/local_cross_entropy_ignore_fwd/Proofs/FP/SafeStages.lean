import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Trace

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem safe_original_0 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "parameter1")
    (hw : 256 ≤ bounds "vge") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage0 256).surfaceBody s := by
  simp [originalStage0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_1 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vge") (hr1 : 256 ≤ bounds "parameter0")
    (hw : 256 ≤ bounds "vwhere") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage1 256).surfaceBody s := by
  simp [originalStage1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_2 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vge") (hr1 : 256 ≤ bounds "vwhere")
    (hw : 256 ≤ bounds "vwhere_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage2 256).surfaceBody s := by
  simp [originalStage2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_3 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "input0")
    (hw : 262144 ≤ bounds "vto_copy") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage3 262144).surfaceBody s := by
  simp [originalStage3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_4 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vto_copy")
    (hw : 256 ≤ bounds "vmax_1_value") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage4 256).surfaceBody s := by
  simp [originalStage4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_original_5 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vto_copy")
    (hw : 256 ≤ bounds "vmax_1_index") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage5 256).surfaceBody s := by
  simp [originalStage5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_original_6 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vto_copy") (hr1 : 256 ≤ bounds "vmax_1_value")
    (hw : 262144 ≤ bounds "vsub") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage6 262144).surfaceBody s := by
  simp [originalStage6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_7 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vsub")
    (hw : 262144 ≤ bounds "vexp") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage7 262144).surfaceBody s := by
  simp [originalStage7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_8 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vexp")
    (hw : 256 ≤ bounds "vsum_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage8 256).surfaceBody s := by
  simp [originalStage8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_original_9 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vsum_1")
    (hw : 256 ≤ bounds "vlog") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage9 256).surfaceBody s := by
  simp [originalStage9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_11 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vgather") (hr1 : 256 ≤ bounds "vmax_1_value")
    (hw : 256 ≤ bounds "vsub_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage11 256).surfaceBody s := by
  simp [originalStage11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_12 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vsub_1") (hr1 : 256 ≤ bounds "vlog")
    (hw : 256 ≤ bounds "vsub_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage12 256).surfaceBody s := by
  simp [originalStage12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_13 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vsub_2")
    (hw : 256 ≤ bounds "vneg") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage13 256).surfaceBody s := by
  simp [originalStage13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_14 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vge") (hr1 : 256 ≤ bounds "vneg")
    (hw : 256 ≤ bounds "vwhere_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage14 256).surfaceBody s := by
  simp [originalStage14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_15 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vwhere_2")
    (hw : 256 ≤ bounds "out") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage15 256).surfaceBody s := by
  simp [originalStage15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_0 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "parameter1")
    (hw : 256 ≤ bounds "candidate_vge") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage0 256).surfaceBody s := by
  simp [candidateStage0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_1 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vge") (hr1 : 256 ≤ bounds "parameter0")
    (hw : 256 ≤ bounds "candidate_vwhere") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage1 256).surfaceBody s := by
  simp [candidateStage1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_2 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "input0")
    (hw : 262144 ≤ bounds "candidate_vto_copy") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage2 262144).surfaceBody s := by
  simp [candidateStage2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_3 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vwhere")
    (hw : 256 ≤ bounds "candidate_vne") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage3 256).surfaceBody s := by
  simp [candidateStage3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_4 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy")
    (hw : 256 ≤ bounds "candidate_vmax_1_value") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage4 256).surfaceBody s := by
  simp [candidateStage4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_candidate_5 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy")
    (hw : 256 ≤ bounds "candidate_vmax_1_index") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage5 256).surfaceBody s := by
  simp [candidateStage5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_candidate_6 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy") (hr1 : 256 ≤ bounds "candidate_vmax_1_value")
    (hw : 262144 ≤ bounds "candidate_vsub") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage6 262144).surfaceBody s := by
  simp [candidateStage6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_7 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vsub")
    (hw : 262144 ≤ bounds "candidate_vexp") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage7 262144).surfaceBody s := by
  simp [candidateStage7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_8 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vexp")
    (hw : 256 ≤ bounds "candidate_vsum_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage8 256).surfaceBody s := by
  simp [candidateStage8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_candidate_9 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vwhere")
    (hw : 256 ≤ bounds "candidate_vclamp_min") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage9 256).surfaceBody s := by
  simp [candidateStage9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_11 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vgather") (hr1 : 256 ≤ bounds "candidate_vmax_1_value")
    (hw : 256 ≤ bounds "candidate_vsub_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage11 256).surfaceBody s := by
  simp [candidateStage11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_12 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vsum_1")
    (hw : 256 ≤ bounds "candidate_vlog") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage12 256).surfaceBody s := by
  simp [candidateStage12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_13 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vsub_1") (hr1 : 256 ≤ bounds "candidate_vlog")
    (hw : 256 ≤ bounds "candidate_vsub_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage13 256).surfaceBody s := by
  simp [candidateStage13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_14 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vsub_2")
    (hw : 256 ≤ bounds "candidate_vneg") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage14 256).surfaceBody s := by
  simp [candidateStage14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_15 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vne") (hr1 : 256 ≤ bounds "candidate_vneg")
    (hw : 256 ≤ bounds "candidate_vwhere_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage15 256).surfaceBody s := by
  simp [candidateStage15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_16 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vwhere_2")
    (hw : 256 ≤ bounds "out") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage16 256).surfaceBody s := by
  simp [candidateStage16,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,compareLe_real,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
