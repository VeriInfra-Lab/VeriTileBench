import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Loop

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_original_9 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "input1")
    (hw : 256 ≤ bounds "vto_copy_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage9 256).surfaceBody s := by
  simp [originalStage9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_10 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vge") (hr1 : 256 ≤ bounds "vto_copy_1")
    (hw : 256 ≤ bounds "vwhere_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage10 256).surfaceBody s := by
  simp [originalStage10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_original_11 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vwhere_3")
    (hw : 256 ≤ bounds "vneg_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage11 256).surfaceBody s := by
  simp [originalStage11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_12 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vneg_1")
    (hw : 256 ≤ bounds "vneg_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage12 256).surfaceBody s := by
  simp [originalStage12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_13 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vto_copy") (hr1 : 256 ≤ bounds "vmax_1_value")
    (hw : 262144 ≤ bounds "vsub_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage13 262144).surfaceBody s := by
  simp [originalStage13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_original_14 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vsub_3")
    (hw : 262144 ≤ bounds "vexp_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage14 262144).surfaceBody s := by
  simp [originalStage14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_15 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vneg_2") (hr1 : 256 ≤ bounds "vsum_1")
    (hw : 256 ≤ bounds "vdiv") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage15 256).surfaceBody s := by
  simp [originalStage15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_original_16 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vdiv") (hr1 : 262144 ≤ bounds "vexp_1")
    (hw : 262144 ≤ bounds "vmul") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage16 262144).surfaceBody s := by
  simp [originalStage16,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_17 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vmul")
    (hw : 262144 ≤ bounds "vneg_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage17 262144).surfaceBody s := by
  simp [originalStage17,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_18 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vneg_3")
    (hw : 256 ≤ bounds "vsum_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage18 256).surfaceBody s := by
  simp [originalStage18,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_original_19 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vneg_2") (hr1 : 256 ≤ bounds "vsum_2")
    (hw : 256 ≤ bounds "vadd") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage19 256).surfaceBody s := by
  simp [originalStage19,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_original_20 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vneg_3")
    (hw : 262144 ≤ bounds "vneg_4") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage20 262144).surfaceBody s := by
  simp [originalStage20,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_21 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vneg_1")
    (hw : 256 ≤ bounds "vscatter_add") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage21 256).surfaceBody s := by
  simp [originalStage21,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    one_range,one_range_safe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change (i.val/2%128*2+i.val%2)/2%128*2+i.val%2<256; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_23 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vscatter_add") (hr1 : 256 ≤ bounds "vgather_1")
    (hw : 256 ≤ bounds "vadd_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage23 256).surfaceBody s := by
  simp [originalStage23,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_original_24 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vneg_4")
    (hw : 262144 ≤ bounds "vadd_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage24 262144).surfaceBody s := by
  simp [originalStage24,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_25 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vadd_2") (hr1 : 256 ≤ bounds "vwhere_1") (hr2 : 256 ≤ bounds "vadd_1")
    (hw : 262144 ≤ bounds "vscatter") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage25 262144).surfaceBody s := by
  simp [originalStage25,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    one_range,one_range_safe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change (i.val/2048%128*2+i.val/1024%2)/2%128*2+i.val/1024%2<256; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr2; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr2; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_27 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "vgather_2") (hr1 : 256 ≤ bounds "vadd")
    (hw : 256 ≤ bounds "vadd_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage27 256).surfaceBody s := by
  simp [originalStage27,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_original_28 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vscatter")
    (hw : 262144 ≤ bounds "vadd_4") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage28 262144).surfaceBody s := by
  simp [originalStage28,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_29 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vadd_4") (hr1 : 256 ≤ bounds "vmax_1_index") (hr2 : 256 ≤ bounds "vadd_3")
    (hw : 262144 ≤ bounds "vscatter_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage29 262144).surfaceBody s := by
  simp [originalStage29,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    one_range,one_range_safe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr2; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr2; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)

theorem safe_original_30 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vscatter_1")
    (hw : 262144 ≤ bounds "vto_copy_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage30 262144).surfaceBody s := by
  simp [originalStage30,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_original_31 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "vto_copy_2")
    (hw : 262144 ≤ bounds "out") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (originalStage31 262144).surfaceBody s := by
  simp [originalStage31,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_0 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "parameter1")
    (hw : 256 ≤ bounds "candidate_vge") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage0 256).surfaceBody s := by
  simp [candidateStage0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_3 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy")
    (hw : 256 ≤ bounds "candidate_vmax_1_value") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage3 256).surfaceBody s := by
  simp [candidateStage3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_candidate_4 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy")
    (hw : 256 ≤ bounds "candidate_vmax_1_index") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage4 256).surfaceBody s := by
  simp [candidateStage4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + (j.val % 1024)) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_candidate_5 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy") (hr1 : 256 ≤ bounds "candidate_vmax_1_value")
    (hw : 262144 ≤ bounds "candidate_vsub") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage5 262144).surfaceBody s := by
  simp [candidateStage5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_candidate_6 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vsub")
    (hw : 262144 ≤ bounds "candidate_vexp") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage6 262144).surfaceBody s := by
  simp [candidateStage6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_7 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vexp")
    (hw : 256 ≤ bounds "candidate_vsum_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage7 256).surfaceBody s := by
  simp [candidateStage7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i j; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)
    | (intro i j tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2048) + ((i.val % 2) * 1024) + j.val) < 262144; have hi := i.isLt; have hj := j.isLt; omega)

theorem safe_candidate_8 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "input1")
    (hw : 256 ≤ bounds "candidate_vto_copy_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage8 256).surfaceBody s := by
  simp [candidateStage8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_9 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "input0")
    (hw : 262144 ≤ bounds "candidate_vto_copy_2") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage9 262144).surfaceBody s := by
  simp [candidateStage9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_10 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy_2") (hr1 : 256 ≤ bounds "candidate_vmax_1_value")
    (hw : 262144 ≤ bounds "candidate_vsub_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage10 262144).surfaceBody s := by
  simp [candidateStage10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_candidate_11 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vsub_3")
    (hw : 262144 ≤ bounds "candidate_vexp_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage11 262144).surfaceBody s := by
  simp [candidateStage11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_12 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vexp_1") (hr1 : 256 ≤ bounds "candidate_vsum_1")
    (hw : 262144 ≤ bounds "candidate_vdiv") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage12 262144).surfaceBody s := by
  simp [candidateStage12,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_candidate_13 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vwhere")
    (hw : 262144 ≤ bounds "candidate_veq") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage13 262144).surfaceBody s := by
  simp [candidateStage13,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_14 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vdiv")
    (hw : 262144 ≤ bounds "candidate_vsub_4") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage14 262144).surfaceBody s := by
  simp [candidateStage14,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_15 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_veq") (hr1 : 262144 ≤ bounds "candidate_vsub_4") (hr2 : 262144 ≤ bounds "candidate_vdiv")
    (hw : 262144 ≤ bounds "candidate_vwhere_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage15 262144).surfaceBody s := by
  simp [candidateStage15,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr2; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr2; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_16 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vwhere")
    (hw : 256 ≤ bounds "candidate_vne_1") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage16 256).surfaceBody s := by
  simp [candidateStage16,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2) % 128) * 2) + (i.val % 2)) < 256; have hi := i.isLt; omega)

theorem safe_candidate_17 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vwhere_3") (hr1 : 256 ≤ bounds "candidate_vto_copy_1")
    (hw : 262144 ≤ bounds "candidate_vmul") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage17 262144).surfaceBody s := by
  simp [candidateStage17,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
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

theorem safe_candidate_18 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 256 ≤ bounds "candidate_vne_1") (hr1 : 262144 ≤ bounds "candidate_vmul")
    (hw : 262144 ≤ bounds "candidate_vwhere_4") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage18 262144).surfaceBody s := by
  simp [candidateStage18,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) < 256; have hi := i.isLt; omega)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr1; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_19 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vwhere_4")
    (hw : 262144 ≤ bounds "candidate_vto_copy_3") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage19 262144).surfaceBody s := by
  simp [candidateStage19,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

theorem safe_candidate_20 (rest : Algebra Carrier) (bounds : RegionName → Nat) (hr0 : 262144 ≤ bounds "candidate_vto_copy_3")
    (hw : 262144 ≤ bounds "out") (s : State Carrier) :
    Safety.traceSafeList (model rest) bounds (candidateStage20 262144).surfaceBody s := by
  simp [candidateStage20,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,integralMod,integralFloorDiv,
    indexed_supported,real_compare_supported,maxima,IntegerExpr.sameShape, State.setReg]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,State.scatter_regs,integralMod,integralFloorDiv]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; exact i.isLt.trans_le hw)
    | (intro i tail; cases tail; exact i.isLt.trans_le hw)
    | (intro i; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)
    | (intro i tail; cases tail; refine Nat.lt_of_lt_of_le ?_ hr0; change ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) < 262144; have hi := i.isLt; omega)

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
