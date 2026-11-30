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


def newMlaKeyKeyGradDotHead := newMlaKeyKeyGradDot.surfaceBody.take 3
def newMlaKeyKeyGradDotLoop :=
  match (newMlaKeyKeyGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newMlaKeyKeyGradDot_split : newMlaKeyKeyGradDot.surfaceBody=
    newMlaKeyKeyGradDotHead ++ [.forRangeDyn "r10_group" (.constNat 0) (.constNat 8) (.constNat 1) newMlaKeyKeyGradDotLoop] := rfl

def newMlaKeyKeyGradDotAddrA (cur i k : Nat) := (((((((cur % 8) * 24576) + (k * 192) + i) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (k * 192) + i) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (k * 192) + i) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (k * 192) + i) % 192))
def newMlaKeyKeyGradDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem newMlaKeyKeyGradDot_a_bound (cur : Nat) (i : Fin 192) (k : Fin 128) :
    newMlaKeyKeyGradDotAddrA cur i.val k.val < 196608 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newMlaKeyKeyGradDotAddrA
  omega

theorem newMlaKeyKeyGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newMlaKeyKeyGradDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newMlaKeyKeyGradDotAddrB
  omega

def newMlaKeyKeyGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [192,128] :=
  fun i=>(s.mem "input0" (newMlaKeyKeyGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newMlaKeyKeyGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_3" (newMlaKeyKeyGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def newMlaKeyKeyGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newMlaKeyKeyGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyKeyGradDotHead,newMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newMlaKeyKeyGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newMlaKeyKeyGradDotHead s := by
  simp [newMlaKeyKeyGradDotHead,newMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newMlaKeyKeyGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 192 128 128 "r10_row" "r10_col" "r10_lane" (newMlaKeyKeyGradDotPrepare M s).val := by
  constructor <;> simp [newMlaKeyKeyGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newMlaKeyKeyGradDotLoadA := newMlaKeyKeyGradDotLoop.take 1
def newMlaKeyKeyGradDotLoadB := (newMlaKeyKeyGradDotLoop.drop 1).take 1
def newMlaKeyKeyGradDotCompute := newMlaKeyKeyGradDotLoop.drop 2

theorem newMlaKeyKeyGradDot_parts :
    newMlaKeyKeyGradDotLoop=newMlaKeyKeyGradDotLoadA++newMlaKeyKeyGradDotLoadB++newMlaKeyKeyGradDotCompute := rfl

structure NewMlaKeyKeyGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 192 128 128 "r10_row" "r10_col" "r10_lane" s
  group : s.regs .nat [] "r10_group"=some (fun _=>cur)

def newMlaKeyKeyGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M newMlaKeyKeyGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyKeyGradDotLoadA,newMlaKeyKeyGradDotLoop,newMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaKeyKeyGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input0") :
    Safety.traceSafeList M b newMlaKeyKeyGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaKeyKeyGradDotLoadA,newMlaKeyKeyGradDotLoop,newMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaKeyKeyGradDot_a_bound cur x y).trans_le access

theorem newMlaKeyKeyGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    (newMlaKeyKeyGradDotLoadARun M s cur h).val.regs .bf16 [192,128] "r10_left" =
      some (newMlaKeyKeyGradDotInputA s cur) := by
  simp [newMlaKeyKeyGradDotLoadARun,State.setReg]
  rfl

theorem newMlaKeyKeyGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    NewMlaKeyKeyGradDotReady (newMlaKeyKeyGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaKeyKeyGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaKeyKeyGradDotLoadARun,State.setReg,h.group]

theorem newMlaKeyKeyGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    (newMlaKeyKeyGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaKeyKeyGradDotLoadA_reg
#axiomsClean newMlaKeyKeyGradDotLoadA_safe

def newMlaKeyKeyGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    {t : State Carrier // run M newMlaKeyKeyGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaKeyKeyGradDotLoadB,newMlaKeyKeyGradDotLoop,newMlaKeyKeyGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaKeyKeyGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "candidate_vto_copy_3") :
    Safety.traceSafeList M b newMlaKeyKeyGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaKeyKeyGradDotLoadB,newMlaKeyKeyGradDotLoop,newMlaKeyKeyGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaKeyKeyGradDot_b_bound cur x y).trans_le access

theorem newMlaKeyKeyGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    (newMlaKeyKeyGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r10_right" =
      some (newMlaKeyKeyGradDotInputB s cur) := by
  simp [newMlaKeyKeyGradDotLoadBRun,State.setReg]
  rfl

theorem newMlaKeyKeyGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    NewMlaKeyKeyGradDotReady (newMlaKeyKeyGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaKeyKeyGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaKeyKeyGradDotLoadBRun,State.setReg,h.group]

theorem newMlaKeyKeyGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaKeyKeyGradDotReady s cur) :
    (newMlaKeyKeyGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaKeyKeyGradDotLoadB_reg
#axiomsClean newMlaKeyKeyGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
