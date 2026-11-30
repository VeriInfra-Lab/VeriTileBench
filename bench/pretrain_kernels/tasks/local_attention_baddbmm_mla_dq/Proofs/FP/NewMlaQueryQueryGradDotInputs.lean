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


def newMlaQueryQueryGradDotHead := newMlaQueryQueryGradDot.surfaceBody.take 3
def newMlaQueryQueryGradDotLoop :=
  match (newMlaQueryQueryGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newMlaQueryQueryGradDot_split : newMlaQueryQueryGradDot.surfaceBody=
    newMlaQueryQueryGradDotHead ++ [.forRangeDyn "r10_group" (.constNat 0) (.constNat 8) (.constNat 1) newMlaQueryQueryGradDotLoop] := rfl

def newMlaQueryQueryGradDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def newMlaQueryQueryGradDotAddrB (cur k j : Nat) := (((((((cur % 8) * 24576) + (k * 192) + j) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (k * 192) + j) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (k * 192) + j) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (k * 192) + j) % 192))

theorem newMlaQueryQueryGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newMlaQueryQueryGradDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newMlaQueryQueryGradDotAddrA
  omega

theorem newMlaQueryQueryGradDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 192) :
    newMlaQueryQueryGradDotAddrB cur k.val j.val < 196608 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newMlaQueryQueryGradDotAddrB
  omega

def newMlaQueryQueryGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_3" (newMlaQueryQueryGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newMlaQueryQueryGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,192] :=
  fun i=>(s.mem "input1" (newMlaQueryQueryGradDotAddrB cur i.1.val i.2.1.val)).read .bf16

def newMlaQueryQueryGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newMlaQueryQueryGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaQueryQueryGradDotHead,newMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newMlaQueryQueryGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newMlaQueryQueryGradDotHead s := by
  simp [newMlaQueryQueryGradDotHead,newMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newMlaQueryQueryGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 128 192 128 "r10_row" "r10_col" "r10_lane" (newMlaQueryQueryGradDotPrepare M s).val := by
  constructor <;> simp [newMlaQueryQueryGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newMlaQueryQueryGradDotLoadA := newMlaQueryQueryGradDotLoop.take 1
def newMlaQueryQueryGradDotLoadB := (newMlaQueryQueryGradDotLoop.drop 1).take 1
def newMlaQueryQueryGradDotCompute := newMlaQueryQueryGradDotLoop.drop 2

theorem newMlaQueryQueryGradDot_parts :
    newMlaQueryQueryGradDotLoop=newMlaQueryQueryGradDotLoadA++newMlaQueryQueryGradDotLoadB++newMlaQueryQueryGradDotCompute := rfl

structure NewMlaQueryQueryGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 128 192 128 "r10_row" "r10_col" "r10_lane" s
  group : s.regs .nat [] "r10_group"=some (fun _=>cur)

def newMlaQueryQueryGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M newMlaQueryQueryGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaQueryQueryGradDotLoadA,newMlaQueryQueryGradDotLoop,newMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaQueryQueryGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "candidate_vto_copy_3") :
    Safety.traceSafeList M b newMlaQueryQueryGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaQueryQueryGradDotLoadA,newMlaQueryQueryGradDotLoop,newMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaQueryQueryGradDot_a_bound cur x y).trans_le access

theorem newMlaQueryQueryGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    (newMlaQueryQueryGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r10_left" =
      some (newMlaQueryQueryGradDotInputA s cur) := by
  simp [newMlaQueryQueryGradDotLoadARun,State.setReg]
  rfl

theorem newMlaQueryQueryGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    NewMlaQueryQueryGradDotReady (newMlaQueryQueryGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaQueryQueryGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaQueryQueryGradDotLoadARun,State.setReg,h.group]

theorem newMlaQueryQueryGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    (newMlaQueryQueryGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaQueryQueryGradDotLoadA_reg
#axiomsClean newMlaQueryQueryGradDotLoadA_safe

def newMlaQueryQueryGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M newMlaQueryQueryGradDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaQueryQueryGradDotLoadB,newMlaQueryQueryGradDotLoop,newMlaQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaQueryQueryGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input1") :
    Safety.traceSafeList M b newMlaQueryQueryGradDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaQueryQueryGradDotLoadB,newMlaQueryQueryGradDotLoop,newMlaQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaQueryQueryGradDot_b_bound cur x y).trans_le access

theorem newMlaQueryQueryGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    (newMlaQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,192] "r10_right" =
      some (newMlaQueryQueryGradDotInputB s cur) := by
  simp [newMlaQueryQueryGradDotLoadBRun,State.setReg]
  rfl

theorem newMlaQueryQueryGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    NewMlaQueryQueryGradDotReady (newMlaQueryQueryGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaQueryQueryGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaQueryQueryGradDotLoadBRun,State.setReg,h.group]

theorem newMlaQueryQueryGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaQueryQueryGradDotReady s cur) :
    (newMlaQueryQueryGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaQueryQueryGradDotLoadB_reg
#axiomsClean newMlaQueryQueryGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
