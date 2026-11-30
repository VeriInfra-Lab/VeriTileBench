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


def newValueEndDotHead := newValueEndDot.surfaceBody.take 3
def newValueEndDotLoop :=
  match (newValueEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newValueEndDot_split : newValueEndDot.surfaceBody=
    newValueEndDotHead ++ [.forRangeDyn "r6_group" (.constNat 0) (.constNat 32) (.constNat 1) newValueEndDotLoop] := rfl

def newValueEndDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (k * 128) + i) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + i) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + i) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + i) % 128))
def newValueEndDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 2048) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128))

theorem newValueEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newValueEndDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newValueEndDotAddrA
  omega

theorem newValueEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newValueEndDotAddrB cur k.val j.val < 524288 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newValueEndDotAddrB
  omega

def newValueEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_1" (newValueEndDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newValueEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (newValueEndDotAddrB cur i.1.val i.2.1.val)).read .bf16

def newValueEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newValueEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newValueEndDotHead,newValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newValueEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newValueEndDotHead s := by
  simp [newValueEndDotHead,newValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newValueEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r6_row" "r6_col" "r6_lane" (newValueEndDotPrepare M s).val := by
  constructor <;> simp [newValueEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newValueEndDotLoadA := newValueEndDotLoop.take 1
def newValueEndDotLoadB := (newValueEndDotLoop.drop 1).take 1
def newValueEndDotCompute := newValueEndDotLoop.drop 2

theorem newValueEndDot_parts :
    newValueEndDotLoop=newValueEndDotLoadA++newValueEndDotLoadB++newValueEndDotCompute := rfl

structure NewValueEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s
  group : s.regs .nat [] "r6_group"=some (fun _=>cur)

def newValueEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    {t : State Carrier // run M newValueEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newValueEndDotLoadA,newValueEndDotLoop,newValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newValueEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b newValueEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newValueEndDotLoadA,newValueEndDotLoop,newValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newValueEndDot_a_bound cur x y).trans_le access

theorem newValueEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    (newValueEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r6_left" =
      some (newValueEndDotInputA s cur) := by
  simp [newValueEndDotLoadARun,State.setReg]
  rfl

theorem newValueEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    NewValueEndDotReady (newValueEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newValueEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newValueEndDotLoadARun,State.setReg,h.group]

theorem newValueEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    (newValueEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newValueEndDotLoadA_reg
#axiomsClean newValueEndDotLoadA_safe

def newValueEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    {t : State Carrier // run M newValueEndDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newValueEndDotLoadB,newValueEndDotLoop,newValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newValueEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input2") :
    Safety.traceSafeList M b newValueEndDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [newValueEndDotLoadB,newValueEndDotLoop,newValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newValueEndDot_b_bound cur x y).trans_le access

theorem newValueEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    (newValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_right" =
      some (newValueEndDotInputB s cur) := by
  simp [newValueEndDotLoadBRun,State.setReg]
  rfl

theorem newValueEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    NewValueEndDotReady (newValueEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newValueEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newValueEndDotLoadBRun,State.setReg,h.group]

theorem newValueEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewValueEndDotReady s cur) :
    (newValueEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newValueEndDotLoadB_reg
#axiomsClean newValueEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
