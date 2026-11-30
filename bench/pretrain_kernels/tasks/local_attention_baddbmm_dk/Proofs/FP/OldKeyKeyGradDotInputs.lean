import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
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


def oldKeyKeyGradDotHead := oldKeyKeyGradDot.surfaceBody.take 3
def oldKeyKeyGradDotLoop :=
  match (oldKeyKeyGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldKeyKeyGradDot_split : oldKeyKeyGradDot.surfaceBody=
    oldKeyKeyGradDotHead ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 32) (.constNat 1) oldKeyKeyGradDotLoop] := rfl

def oldKeyKeyGradDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (k * 128) + i) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + i) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + i) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + i) % 128))
def oldKeyKeyGradDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128))

theorem oldKeyKeyGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldKeyKeyGradDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldKeyKeyGradDotAddrA
  omega

theorem oldKeyKeyGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldKeyKeyGradDotAddrB cur k.val j.val < 524288 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldKeyKeyGradDotAddrB
  omega

def oldKeyKeyGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input0" (oldKeyKeyGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldKeyKeyGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vmul_1" (oldKeyKeyGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def oldKeyKeyGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldKeyKeyGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldKeyKeyGradDotHead,oldKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldKeyKeyGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldKeyKeyGradDotHead s := by
  simp [oldKeyKeyGradDotHead,oldKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldKeyKeyGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r12_row" "r12_col" "r12_lane" (oldKeyKeyGradDotPrepare M s).val := by
  constructor <;> simp [oldKeyKeyGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldKeyKeyGradDotLoadA := oldKeyKeyGradDotLoop.take 1
def oldKeyKeyGradDotLoadB := (oldKeyKeyGradDotLoop.drop 1).take 1
def oldKeyKeyGradDotCompute := oldKeyKeyGradDotLoop.drop 2

theorem oldKeyKeyGradDot_parts :
    oldKeyKeyGradDotLoop=oldKeyKeyGradDotLoadA++oldKeyKeyGradDotLoadB++oldKeyKeyGradDotCompute := rfl

structure OldKeyKeyGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def oldKeyKeyGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M oldKeyKeyGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldKeyKeyGradDotLoadA,oldKeyKeyGradDotLoop,oldKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldKeyKeyGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input0") :
    Safety.traceSafeList M b oldKeyKeyGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldKeyKeyGradDotLoadA,oldKeyKeyGradDotLoop,oldKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldKeyKeyGradDot_a_bound cur x y).trans_le access

theorem oldKeyKeyGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    (oldKeyKeyGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r12_left" =
      some (oldKeyKeyGradDotInputA s cur) := by
  simp [oldKeyKeyGradDotLoadARun,State.setReg]
  rfl

theorem oldKeyKeyGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    OldKeyKeyGradDotReady (oldKeyKeyGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldKeyKeyGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldKeyKeyGradDotLoadARun,State.setReg,h.group]

theorem oldKeyKeyGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    (oldKeyKeyGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldKeyKeyGradDotLoadA_reg
#axiomsClean oldKeyKeyGradDotLoadA_safe

def oldKeyKeyGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M oldKeyKeyGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldKeyKeyGradDotLoadB,oldKeyKeyGradDotLoop,oldKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldKeyKeyGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "vmul_1") :
    Safety.traceSafeList M b oldKeyKeyGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [oldKeyKeyGradDotLoadB,oldKeyKeyGradDotLoop,oldKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldKeyKeyGradDot_b_bound cur x y).trans_le access

theorem oldKeyKeyGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    (oldKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r12_right" =
      some (oldKeyKeyGradDotInputB s cur) := by
  simp [oldKeyKeyGradDotLoadBRun,State.setReg]
  rfl

theorem oldKeyKeyGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    OldKeyKeyGradDotReady (oldKeyKeyGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldKeyKeyGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldKeyKeyGradDotLoadBRun,State.setReg,h.group]

theorem oldKeyKeyGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldKeyKeyGradDotReady s cur) :
    (oldKeyKeyGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldKeyKeyGradDotLoadB_reg
#axiomsClean oldKeyKeyGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
