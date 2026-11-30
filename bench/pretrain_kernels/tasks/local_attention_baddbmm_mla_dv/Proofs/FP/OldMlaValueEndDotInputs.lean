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


def oldMlaValueEndDotHead := oldMlaValueEndDot.surfaceBody.take 3
def oldMlaValueEndDotLoop :=
  match (oldMlaValueEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldMlaValueEndDot_split : oldMlaValueEndDot.surfaceBody=
    oldMlaValueEndDotHead ++ [.forRangeDyn "r8_group" (.constNat 0) (.constNat 8) (.constNat 1) oldMlaValueEndDotLoop] := rfl

def oldMlaValueEndDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (k * 128) + i) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + i) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + i) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + i) % 128))
def oldMlaValueEndDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 512) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem oldMlaValueEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldMlaValueEndDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldMlaValueEndDotAddrA
  omega

theorem oldMlaValueEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldMlaValueEndDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldMlaValueEndDotAddrB
  omega

def oldMlaValueEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vto_copy_1" (oldMlaValueEndDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldMlaValueEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (oldMlaValueEndDotAddrB cur i.1.val i.2.1.val)).read .bf16

def oldMlaValueEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldMlaValueEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaValueEndDotHead,oldMlaValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldMlaValueEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldMlaValueEndDotHead s := by
  simp [oldMlaValueEndDotHead,oldMlaValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldMlaValueEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (oldMlaValueEndDotPrepare M s).val := by
  constructor <;> simp [oldMlaValueEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldMlaValueEndDotLoadA := oldMlaValueEndDotLoop.take 1
def oldMlaValueEndDotLoadB := (oldMlaValueEndDotLoop.drop 1).take 1
def oldMlaValueEndDotCompute := oldMlaValueEndDotLoop.drop 2

theorem oldMlaValueEndDot_parts :
    oldMlaValueEndDotLoop=oldMlaValueEndDotLoadA++oldMlaValueEndDotLoadB++oldMlaValueEndDotCompute := rfl

structure OldMlaValueEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group"=some (fun _=>cur)

def oldMlaValueEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    {t : State Carrier // run M oldMlaValueEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaValueEndDotLoadA,oldMlaValueEndDotLoop,oldMlaValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaValueEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "vto_copy_1") :
    Safety.traceSafeList M b oldMlaValueEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaValueEndDotLoadA,oldMlaValueEndDotLoop,oldMlaValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaValueEndDot_a_bound cur x y).trans_le access

theorem oldMlaValueEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    (oldMlaValueEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r8_left" =
      some (oldMlaValueEndDotInputA s cur) := by
  simp [oldMlaValueEndDotLoadARun,State.setReg]
  rfl

theorem oldMlaValueEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    OldMlaValueEndDotReady (oldMlaValueEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaValueEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaValueEndDotLoadARun,State.setReg,h.group]

theorem oldMlaValueEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    (oldMlaValueEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaValueEndDotLoadA_reg
#axiomsClean oldMlaValueEndDotLoadA_safe

def oldMlaValueEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    {t : State Carrier // run M oldMlaValueEndDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaValueEndDotLoadB,oldMlaValueEndDotLoop,oldMlaValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaValueEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") :
    Safety.traceSafeList M b oldMlaValueEndDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaValueEndDotLoadB,oldMlaValueEndDotLoop,oldMlaValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaValueEndDot_b_bound cur x y).trans_le access

theorem oldMlaValueEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    (oldMlaValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_right" =
      some (oldMlaValueEndDotInputB s cur) := by
  simp [oldMlaValueEndDotLoadBRun,State.setReg]
  rfl

theorem oldMlaValueEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    OldMlaValueEndDotReady (oldMlaValueEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaValueEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaValueEndDotLoadBRun,State.setReg,h.group]

theorem oldMlaValueEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaValueEndDotReady s cur) :
    (oldMlaValueEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaValueEndDotLoadB_reg
#axiomsClean oldMlaValueEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
