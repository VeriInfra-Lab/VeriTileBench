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


def newKeyKeyGradDotHead := newKeyKeyGradDot.surfaceBody.take 3
def newKeyKeyGradDotLoop :=
  match (newKeyKeyGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newKeyKeyGradDot_split : newKeyKeyGradDot.surfaceBody=
    newKeyKeyGradDotHead ++ [.forRangeDyn "r10_group" (.constNat 0) (.constNat 32) (.constNat 1) newKeyKeyGradDotLoop] := rfl

def newKeyKeyGradDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (k * 128) + i) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + i) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + i) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + i) % 128))
def newKeyKeyGradDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128))

theorem newKeyKeyGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newKeyKeyGradDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newKeyKeyGradDotAddrA
  omega

theorem newKeyKeyGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newKeyKeyGradDotAddrB cur k.val j.val < 524288 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newKeyKeyGradDotAddrB
  omega

def newKeyKeyGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input0" (newKeyKeyGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newKeyKeyGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_3" (newKeyKeyGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def newKeyKeyGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newKeyKeyGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newKeyKeyGradDotHead,newKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newKeyKeyGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newKeyKeyGradDotHead s := by
  simp [newKeyKeyGradDotHead,newKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newKeyKeyGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r10_row" "r10_col" "r10_lane" (newKeyKeyGradDotPrepare M s).val := by
  constructor <;> simp [newKeyKeyGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newKeyKeyGradDotLoadA := newKeyKeyGradDotLoop.take 1
def newKeyKeyGradDotLoadB := (newKeyKeyGradDotLoop.drop 1).take 1
def newKeyKeyGradDotCompute := newKeyKeyGradDotLoop.drop 2

theorem newKeyKeyGradDot_parts :
    newKeyKeyGradDotLoop=newKeyKeyGradDotLoadA++newKeyKeyGradDotLoadB++newKeyKeyGradDotCompute := rfl

structure NewKeyKeyGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r10_row" "r10_col" "r10_lane" s
  group : s.regs .nat [] "r10_group"=some (fun _=>cur)

def newKeyKeyGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M newKeyKeyGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newKeyKeyGradDotLoadA,newKeyKeyGradDotLoop,newKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newKeyKeyGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input0") :
    Safety.traceSafeList M b newKeyKeyGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newKeyKeyGradDotLoadA,newKeyKeyGradDotLoop,newKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newKeyKeyGradDot_a_bound cur x y).trans_le access

theorem newKeyKeyGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    (newKeyKeyGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r10_left" =
      some (newKeyKeyGradDotInputA s cur) := by
  simp [newKeyKeyGradDotLoadARun,State.setReg]
  rfl

theorem newKeyKeyGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    NewKeyKeyGradDotReady (newKeyKeyGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newKeyKeyGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newKeyKeyGradDotLoadARun,State.setReg,h.group]

theorem newKeyKeyGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    (newKeyKeyGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newKeyKeyGradDotLoadA_reg
#axiomsClean newKeyKeyGradDotLoadA_safe

def newKeyKeyGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M newKeyKeyGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newKeyKeyGradDotLoadB,newKeyKeyGradDotLoop,newKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newKeyKeyGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "candidate_vto_copy_3") :
    Safety.traceSafeList M b newKeyKeyGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [newKeyKeyGradDotLoadB,newKeyKeyGradDotLoop,newKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newKeyKeyGradDot_b_bound cur x y).trans_le access

theorem newKeyKeyGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    (newKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r10_right" =
      some (newKeyKeyGradDotInputB s cur) := by
  simp [newKeyKeyGradDotLoadBRun,State.setReg]
  rfl

theorem newKeyKeyGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    NewKeyKeyGradDotReady (newKeyKeyGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newKeyKeyGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newKeyKeyGradDotLoadBRun,State.setReg,h.group]

theorem newKeyKeyGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewKeyKeyGradDotReady s cur) :
    (newKeyKeyGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newKeyKeyGradDotLoadB_reg
#axiomsClean newKeyKeyGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
