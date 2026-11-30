import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.MlaKeySource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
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


def oldMlaKeyKeyGradDotHead := oldMlaKeyKeyGradDot.surfaceBody.take 3
def oldMlaKeyKeyGradDotLoop :=
  match (oldMlaKeyKeyGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldMlaKeyKeyGradDot_split : oldMlaKeyKeyGradDot.surfaceBody=
    oldMlaKeyKeyGradDotHead ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 8) (.constNat 1) oldMlaKeyKeyGradDotLoop] := rfl

def oldMlaKeyKeyGradDotAddrA (cur i k : Nat) := (((((((cur % 8) * 24576) + (k * 192) + i) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (k * 192) + i) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (k * 192) + i) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (k * 192) + i) % 192))
def oldMlaKeyKeyGradDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem oldMlaKeyKeyGradDot_a_bound (cur : Nat) (i : Fin 192) (k : Fin 128) :
    oldMlaKeyKeyGradDotAddrA cur i.val k.val < 196608 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldMlaKeyKeyGradDotAddrA
  omega

theorem oldMlaKeyKeyGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldMlaKeyKeyGradDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldMlaKeyKeyGradDotAddrB
  omega

def oldMlaKeyKeyGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [192,128] :=
  fun i=>(s.mem "input0" (oldMlaKeyKeyGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldMlaKeyKeyGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vmul_1" (oldMlaKeyKeyGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def oldMlaKeyKeyGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldMlaKeyKeyGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaKeyKeyGradDotHead,oldMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldMlaKeyKeyGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldMlaKeyKeyGradDotHead s := by
  simp [oldMlaKeyKeyGradDotHead,oldMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldMlaKeyKeyGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" (oldMlaKeyKeyGradDotPrepare M s).val := by
  constructor <;> simp [oldMlaKeyKeyGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldMlaKeyKeyGradDotLoadA := oldMlaKeyKeyGradDotLoop.take 1
def oldMlaKeyKeyGradDotLoadB := (oldMlaKeyKeyGradDotLoop.drop 1).take 1
def oldMlaKeyKeyGradDotCompute := oldMlaKeyKeyGradDotLoop.drop 2

theorem oldMlaKeyKeyGradDot_parts :
    oldMlaKeyKeyGradDotLoop=oldMlaKeyKeyGradDotLoadA++oldMlaKeyKeyGradDotLoadB++oldMlaKeyKeyGradDotCompute := rfl

structure OldMlaKeyKeyGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def oldMlaKeyKeyGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M oldMlaKeyKeyGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaKeyKeyGradDotLoadA,oldMlaKeyKeyGradDotLoop,oldMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaKeyKeyGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input0") :
    Safety.traceSafeList M b oldMlaKeyKeyGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaKeyKeyGradDotLoadA,oldMlaKeyKeyGradDotLoop,oldMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaKeyKeyGradDot_a_bound cur x y).trans_le access

theorem oldMlaKeyKeyGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    (oldMlaKeyKeyGradDotLoadARun M s cur h).val.regs .bf16 [192,128] "r12_left" =
      some (oldMlaKeyKeyGradDotInputA s cur) := by
  simp [oldMlaKeyKeyGradDotLoadARun,State.setReg]
  rfl

theorem oldMlaKeyKeyGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    OldMlaKeyKeyGradDotReady (oldMlaKeyKeyGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaKeyKeyGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaKeyKeyGradDotLoadARun,State.setReg,h.group]

theorem oldMlaKeyKeyGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    (oldMlaKeyKeyGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaKeyKeyGradDotLoadA_reg
#axiomsClean oldMlaKeyKeyGradDotLoadA_safe

def oldMlaKeyKeyGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M oldMlaKeyKeyGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaKeyKeyGradDotLoadB,oldMlaKeyKeyGradDotLoop,oldMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaKeyKeyGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "vmul_1") :
    Safety.traceSafeList M b oldMlaKeyKeyGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaKeyKeyGradDotLoadB,oldMlaKeyKeyGradDotLoop,oldMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaKeyKeyGradDot_b_bound cur x y).trans_le access

theorem oldMlaKeyKeyGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    (oldMlaKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r12_right" =
      some (oldMlaKeyKeyGradDotInputB s cur) := by
  simp [oldMlaKeyKeyGradDotLoadBRun,State.setReg]
  rfl

theorem oldMlaKeyKeyGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    OldMlaKeyKeyGradDotReady (oldMlaKeyKeyGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaKeyKeyGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaKeyKeyGradDotLoadBRun,State.setReg,h.group]

theorem oldMlaKeyKeyGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyKeyGradDotReady s cur) :
    (oldMlaKeyKeyGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaKeyKeyGradDotLoadB_reg
#axiomsClean oldMlaKeyKeyGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
