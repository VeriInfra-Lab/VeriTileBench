import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.DotBase

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def oldValueEndDotHead := oldValueEndDot.surfaceBody.take 3
def oldValueEndDotLoop :=
  match (oldValueEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldValueEndDot_split : oldValueEndDot.surfaceBody=
    oldValueEndDotHead ++ [.forRangeDyn "r8_group" (.constNat 0) (.constNat 32) (.constNat 1) oldValueEndDotLoop] := rfl

def oldValueEndDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (k * 128) + i) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + i) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + i) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + i) % 128))
def oldValueEndDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 2048) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128))

theorem oldValueEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldValueEndDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldValueEndDotAddrA
  omega

theorem oldValueEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldValueEndDotAddrB cur k.val j.val < 524288 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldValueEndDotAddrB
  omega

def oldValueEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vto_copy_1" (oldValueEndDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldValueEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (oldValueEndDotAddrB cur i.1.val i.2.1.val)).read .bf16

def oldValueEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldValueEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldValueEndDotHead,oldValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldValueEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldValueEndDotHead s := by
  simp [oldValueEndDotHead,oldValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldValueEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (oldValueEndDotPrepare M s).val := by
  constructor <;> simp [oldValueEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldValueEndDotLoadA := oldValueEndDotLoop.take 1
def oldValueEndDotLoadB := (oldValueEndDotLoop.drop 1).take 1
def oldValueEndDotCompute := oldValueEndDotLoop.drop 2

theorem oldValueEndDot_parts :
    oldValueEndDotLoop=oldValueEndDotLoadA++oldValueEndDotLoadB++oldValueEndDotCompute := rfl

structure OldValueEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group"=some (fun _=>cur)

def oldValueEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    {t : State Carrier // run M oldValueEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldValueEndDotLoadA,oldValueEndDotLoop,oldValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldValueEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "vto_copy_1") :
    Safety.traceSafeList M b oldValueEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldValueEndDotLoadA,oldValueEndDotLoop,oldValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldValueEndDot_a_bound cur x y).trans_le access

theorem oldValueEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    (oldValueEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r8_left" =
      some (oldValueEndDotInputA s cur) := by
  simp [oldValueEndDotLoadARun,State.setReg]
  rfl

theorem oldValueEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    OldValueEndDotReady (oldValueEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldValueEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldValueEndDotLoadARun,State.setReg,h.group]

theorem oldValueEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    (oldValueEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldValueEndDotLoadA_reg
#axiomsClean oldValueEndDotLoadA_safe

def oldValueEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    {t : State Carrier // run M oldValueEndDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldValueEndDotLoadB,oldValueEndDotLoop,oldValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldValueEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input2") :
    Safety.traceSafeList M b oldValueEndDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [oldValueEndDotLoadB,oldValueEndDotLoop,oldValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldValueEndDot_b_bound cur x y).trans_le access

theorem oldValueEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    (oldValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_right" =
      some (oldValueEndDotInputB s cur) := by
  simp [oldValueEndDotLoadBRun,State.setReg]
  rfl

theorem oldValueEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    OldValueEndDotReady (oldValueEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldValueEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldValueEndDotLoadBRun,State.setReg,h.group]

theorem oldValueEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldValueEndDotReady s cur) :
    (oldValueEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldValueEndDotLoadB_reg
#axiomsClean oldValueEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
