import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.MlaKeySource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.GroupLoop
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


def oldMlaKeyScoreGradDotHead := oldMlaKeyScoreGradDot.surfaceBody.take 3
def oldMlaKeyScoreGradDotLoop :=
  match (oldMlaKeyScoreGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldMlaKeyScoreGradDot_split : oldMlaKeyScoreGradDot.surfaceBody=
    oldMlaKeyScoreGradDotHead ++ [.forRangeDyn "r7_group" (.constNat 0) (.constNat 8) (.constNat 1) oldMlaKeyScoreGradDotLoop] := rfl

def oldMlaKeyScoreGradDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 512) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def oldMlaKeyScoreGradDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (j * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (j * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (j * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (j * 128) + k) % 128))

theorem oldMlaKeyScoreGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldMlaKeyScoreGradDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldMlaKeyScoreGradDotAddrA
  omega

theorem oldMlaKeyScoreGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldMlaKeyScoreGradDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldMlaKeyScoreGradDotAddrB
  omega

def oldMlaKeyScoreGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input3" (oldMlaKeyScoreGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldMlaKeyScoreGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (oldMlaKeyScoreGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def oldMlaKeyScoreGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldMlaKeyScoreGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaKeyScoreGradDotHead,oldMlaKeyScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldMlaKeyScoreGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldMlaKeyScoreGradDotHead s := by
  simp [oldMlaKeyScoreGradDotHead,oldMlaKeyScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldMlaKeyScoreGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r7_row" "r7_col" "r7_lane" (oldMlaKeyScoreGradDotPrepare M s).val := by
  constructor <;> simp [oldMlaKeyScoreGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldMlaKeyScoreGradDotLoadA := oldMlaKeyScoreGradDotLoop.take 1
def oldMlaKeyScoreGradDotLoadB := (oldMlaKeyScoreGradDotLoop.drop 1).take 1
def oldMlaKeyScoreGradDotCompute := oldMlaKeyScoreGradDotLoop.drop 2

theorem oldMlaKeyScoreGradDot_parts :
    oldMlaKeyScoreGradDotLoop=oldMlaKeyScoreGradDotLoadA++oldMlaKeyScoreGradDotLoadB++oldMlaKeyScoreGradDotCompute := rfl

structure OldMlaKeyScoreGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r7_row" "r7_col" "r7_lane" s
  group : s.regs .nat [] "r7_group"=some (fun _=>cur)

def oldMlaKeyScoreGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    {t : State Carrier // run M oldMlaKeyScoreGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaKeyScoreGradDotLoadA,oldMlaKeyScoreGradDotLoop,oldMlaKeyScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaKeyScoreGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input3") :
    Safety.traceSafeList M b oldMlaKeyScoreGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaKeyScoreGradDotLoadA,oldMlaKeyScoreGradDotLoop,oldMlaKeyScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaKeyScoreGradDot_a_bound cur x y).trans_le access

theorem oldMlaKeyScoreGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    (oldMlaKeyScoreGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r7_left" =
      some (oldMlaKeyScoreGradDotInputA s cur) := by
  simp [oldMlaKeyScoreGradDotLoadARun,State.setReg]
  rfl

theorem oldMlaKeyScoreGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    OldMlaKeyScoreGradDotReady (oldMlaKeyScoreGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaKeyScoreGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaKeyScoreGradDotLoadARun,State.setReg,h.group]

theorem oldMlaKeyScoreGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    (oldMlaKeyScoreGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaKeyScoreGradDotLoadA_reg
#axiomsClean oldMlaKeyScoreGradDotLoadA_safe

def oldMlaKeyScoreGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    {t : State Carrier // run M oldMlaKeyScoreGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaKeyScoreGradDotLoadB,oldMlaKeyScoreGradDotLoop,oldMlaKeyScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaKeyScoreGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") :
    Safety.traceSafeList M b oldMlaKeyScoreGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaKeyScoreGradDotLoadB,oldMlaKeyScoreGradDotLoop,oldMlaKeyScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaKeyScoreGradDot_b_bound cur x y).trans_le access

theorem oldMlaKeyScoreGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    (oldMlaKeyScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r7_right" =
      some (oldMlaKeyScoreGradDotInputB s cur) := by
  simp [oldMlaKeyScoreGradDotLoadBRun,State.setReg]
  rfl

theorem oldMlaKeyScoreGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    OldMlaKeyScoreGradDotReady (oldMlaKeyScoreGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaKeyScoreGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaKeyScoreGradDotLoadBRun,State.setReg,h.group]

theorem oldMlaKeyScoreGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaKeyScoreGradDotReady s cur) :
    (oldMlaKeyScoreGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaKeyScoreGradDotLoadB_reg
#axiomsClean oldMlaKeyScoreGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
