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


def newMlaKeyScoreGradDotHead := newMlaKeyScoreGradDot.surfaceBody.take 3
def newMlaKeyScoreGradDotLoop :=
  match (newMlaKeyScoreGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newMlaKeyScoreGradDot_split : newMlaKeyScoreGradDot.surfaceBody=
    newMlaKeyScoreGradDotHead ++ [.forRangeDyn "r5_group" (.constNat 0) (.constNat 8) (.constNat 1) newMlaKeyScoreGradDotLoop] := rfl

def newMlaKeyScoreGradDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 512) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def newMlaKeyScoreGradDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (j * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (j * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (j * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (j * 128) + k) % 128))

theorem newMlaKeyScoreGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newMlaKeyScoreGradDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newMlaKeyScoreGradDotAddrA
  omega

theorem newMlaKeyScoreGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newMlaKeyScoreGradDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newMlaKeyScoreGradDotAddrB
  omega

def newMlaKeyScoreGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input3" (newMlaKeyScoreGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newMlaKeyScoreGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (newMlaKeyScoreGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def newMlaKeyScoreGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newMlaKeyScoreGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyScoreGradDotHead,newMlaKeyScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newMlaKeyScoreGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newMlaKeyScoreGradDotHead s := by
  simp [newMlaKeyScoreGradDotHead,newMlaKeyScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newMlaKeyScoreGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r5_row" "r5_col" "r5_lane" (newMlaKeyScoreGradDotPrepare M s).val := by
  constructor <;> simp [newMlaKeyScoreGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newMlaKeyScoreGradDotLoadA := newMlaKeyScoreGradDotLoop.take 1
def newMlaKeyScoreGradDotLoadB := (newMlaKeyScoreGradDotLoop.drop 1).take 1
def newMlaKeyScoreGradDotCompute := newMlaKeyScoreGradDotLoop.drop 2

theorem newMlaKeyScoreGradDot_parts :
    newMlaKeyScoreGradDotLoop=newMlaKeyScoreGradDotLoadA++newMlaKeyScoreGradDotLoadB++newMlaKeyScoreGradDotCompute := rfl

structure NewMlaKeyScoreGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r5_row" "r5_col" "r5_lane" s
  group : s.regs .nat [] "r5_group"=some (fun _=>cur)

def newMlaKeyScoreGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    {t : State Carrier // run M newMlaKeyScoreGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyScoreGradDotLoadA,newMlaKeyScoreGradDotLoop,newMlaKeyScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaKeyScoreGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input3") :
    Safety.traceSafeList M b newMlaKeyScoreGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaKeyScoreGradDotLoadA,newMlaKeyScoreGradDotLoop,newMlaKeyScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaKeyScoreGradDot_a_bound cur x y).trans_le access

theorem newMlaKeyScoreGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    (newMlaKeyScoreGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r5_left" =
      some (newMlaKeyScoreGradDotInputA s cur) := by
  simp [newMlaKeyScoreGradDotLoadARun,State.setReg]
  rfl

theorem newMlaKeyScoreGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    NewMlaKeyScoreGradDotReady (newMlaKeyScoreGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaKeyScoreGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaKeyScoreGradDotLoadARun,State.setReg,h.group]

theorem newMlaKeyScoreGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    (newMlaKeyScoreGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaKeyScoreGradDotLoadA_reg
#axiomsClean newMlaKeyScoreGradDotLoadA_safe

def newMlaKeyScoreGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    {t : State Carrier // run M newMlaKeyScoreGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyScoreGradDotLoadB,newMlaKeyScoreGradDotLoop,newMlaKeyScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaKeyScoreGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") :
    Safety.traceSafeList M b newMlaKeyScoreGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaKeyScoreGradDotLoadB,newMlaKeyScoreGradDotLoop,newMlaKeyScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaKeyScoreGradDot_b_bound cur x y).trans_le access

theorem newMlaKeyScoreGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    (newMlaKeyScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r5_right" =
      some (newMlaKeyScoreGradDotInputB s cur) := by
  simp [newMlaKeyScoreGradDotLoadBRun,State.setReg]
  rfl

theorem newMlaKeyScoreGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    NewMlaKeyScoreGradDotReady (newMlaKeyScoreGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaKeyScoreGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaKeyScoreGradDotLoadBRun,State.setReg,h.group]

theorem newMlaKeyScoreGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyScoreGradDotReady s cur) :
    (newMlaKeyScoreGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaKeyScoreGradDotLoadB_reg
#axiomsClean newMlaKeyScoreGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
