import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.MlaQuerySource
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


def oldMlaQueryQueryGradDotHead := oldMlaQueryQueryGradDot.surfaceBody.take 3
def oldMlaQueryQueryGradDotLoop :=
  match (oldMlaQueryQueryGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldMlaQueryQueryGradDot_split : oldMlaQueryQueryGradDot.surfaceBody=
    oldMlaQueryQueryGradDotHead ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 8) (.constNat 1) oldMlaQueryQueryGradDotLoop] := rfl

def oldMlaQueryQueryGradDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def oldMlaQueryQueryGradDotAddrB (cur k j : Nat) := (((((((cur % 8) * 24576) + (j * 128) + k) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (j * 128) + k) / 24576) % 4) * 24576) + (((((cur % 8) * 24576) + (j * 128) + k) % 128) * 192) + (((((cur % 8) * 24576) + (j * 128) + k) / 128) % 192))

theorem oldMlaQueryQueryGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldMlaQueryQueryGradDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldMlaQueryQueryGradDotAddrA
  omega

theorem oldMlaQueryQueryGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 192) :
    oldMlaQueryQueryGradDotAddrB cur k.val j.val < 196608 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldMlaQueryQueryGradDotAddrB
  omega

def oldMlaQueryQueryGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vmul_1" (oldMlaQueryQueryGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldMlaQueryQueryGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,192] :=
  fun i=>(s.mem "input1" (oldMlaQueryQueryGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def oldMlaQueryQueryGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldMlaQueryQueryGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaQueryQueryGradDotHead,oldMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldMlaQueryQueryGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldMlaQueryQueryGradDotHead s := by
  simp [oldMlaQueryQueryGradDotHead,oldMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldMlaQueryQueryGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" (oldMlaQueryQueryGradDotPrepare M s).val := by
  constructor <;> simp [oldMlaQueryQueryGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldMlaQueryQueryGradDotLoadA := oldMlaQueryQueryGradDotLoop.take 1
def oldMlaQueryQueryGradDotLoadB := (oldMlaQueryQueryGradDotLoop.drop 1).take 1
def oldMlaQueryQueryGradDotCompute := oldMlaQueryQueryGradDotLoop.drop 2

theorem oldMlaQueryQueryGradDot_parts :
    oldMlaQueryQueryGradDotLoop=oldMlaQueryQueryGradDotLoadA++oldMlaQueryQueryGradDotLoadB++oldMlaQueryQueryGradDotCompute := rfl

structure OldMlaQueryQueryGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def oldMlaQueryQueryGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M oldMlaQueryQueryGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaQueryQueryGradDotLoadA,oldMlaQueryQueryGradDotLoop,oldMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaQueryQueryGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "vmul_1") :
    Safety.traceSafeList M b oldMlaQueryQueryGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaQueryQueryGradDotLoadA,oldMlaQueryQueryGradDotLoop,oldMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaQueryQueryGradDot_a_bound cur x y).trans_le access

theorem oldMlaQueryQueryGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    (oldMlaQueryQueryGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r12_left" =
      some (oldMlaQueryQueryGradDotInputA s cur) := by
  simp [oldMlaQueryQueryGradDotLoadARun,State.setReg]
  rfl

theorem oldMlaQueryQueryGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    OldMlaQueryQueryGradDotReady (oldMlaQueryQueryGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaQueryQueryGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaQueryQueryGradDotLoadARun,State.setReg,h.group]

theorem oldMlaQueryQueryGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    (oldMlaQueryQueryGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaQueryQueryGradDotLoadA_reg
#axiomsClean oldMlaQueryQueryGradDotLoadA_safe

def oldMlaQueryQueryGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M oldMlaQueryQueryGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaQueryQueryGradDotLoadB,oldMlaQueryQueryGradDotLoop,oldMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaQueryQueryGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input1") :
    Safety.traceSafeList M b oldMlaQueryQueryGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaQueryQueryGradDotLoadB,oldMlaQueryQueryGradDotLoop,oldMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaQueryQueryGradDot_b_bound cur x y).trans_le access

theorem oldMlaQueryQueryGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    (oldMlaQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,192] "r12_right" =
      some (oldMlaQueryQueryGradDotInputB s cur) := by
  simp [oldMlaQueryQueryGradDotLoadBRun,State.setReg]
  rfl

theorem oldMlaQueryQueryGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    OldMlaQueryQueryGradDotReady (oldMlaQueryQueryGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaQueryQueryGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaQueryQueryGradDotLoadBRun,State.setReg,h.group]

theorem oldMlaQueryQueryGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaQueryQueryGradDotReady s cur) :
    (oldMlaQueryQueryGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaQueryQueryGradDotLoadB_reg
#axiomsClean oldMlaQueryQueryGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
