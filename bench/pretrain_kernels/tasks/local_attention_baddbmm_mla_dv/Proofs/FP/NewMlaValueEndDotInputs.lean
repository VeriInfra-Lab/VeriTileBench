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


def newMlaValueEndDotHead := newMlaValueEndDot.surfaceBody.take 3
def newMlaValueEndDotLoop :=
  match (newMlaValueEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newMlaValueEndDot_split : newMlaValueEndDot.surfaceBody=
    newMlaValueEndDotHead ++ [.forRangeDyn "r6_group" (.constNat 0) (.constNat 8) (.constNat 1) newMlaValueEndDotLoop] := rfl

def newMlaValueEndDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (k * 128) + i) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + i) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + i) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + i) % 128))
def newMlaValueEndDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 512) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem newMlaValueEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newMlaValueEndDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newMlaValueEndDotAddrA
  omega

theorem newMlaValueEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newMlaValueEndDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newMlaValueEndDotAddrB
  omega

def newMlaValueEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_1" (newMlaValueEndDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newMlaValueEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (newMlaValueEndDotAddrB cur i.1.val i.2.1.val)).read .bf16

def newMlaValueEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newMlaValueEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaValueEndDotHead,newMlaValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newMlaValueEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newMlaValueEndDotHead s := by
  simp [newMlaValueEndDotHead,newMlaValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newMlaValueEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r6_row" "r6_col" "r6_lane" (newMlaValueEndDotPrepare M s).val := by
  constructor <;> simp [newMlaValueEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newMlaValueEndDotLoadA := newMlaValueEndDotLoop.take 1
def newMlaValueEndDotLoadB := (newMlaValueEndDotLoop.drop 1).take 1
def newMlaValueEndDotCompute := newMlaValueEndDotLoop.drop 2

theorem newMlaValueEndDot_parts :
    newMlaValueEndDotLoop=newMlaValueEndDotLoadA++newMlaValueEndDotLoadB++newMlaValueEndDotCompute := rfl

structure NewMlaValueEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s
  group : s.regs .nat [] "r6_group"=some (fun _=>cur)

def newMlaValueEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    {t : State Carrier // run M newMlaValueEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaValueEndDotLoadA,newMlaValueEndDotLoop,newMlaValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaValueEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b newMlaValueEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaValueEndDotLoadA,newMlaValueEndDotLoop,newMlaValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaValueEndDot_a_bound cur x y).trans_le access

theorem newMlaValueEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    (newMlaValueEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r6_left" =
      some (newMlaValueEndDotInputA s cur) := by
  simp [newMlaValueEndDotLoadARun,State.setReg]
  rfl

theorem newMlaValueEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    NewMlaValueEndDotReady (newMlaValueEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaValueEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaValueEndDotLoadARun,State.setReg,h.group]

theorem newMlaValueEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    (newMlaValueEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaValueEndDotLoadA_reg
#axiomsClean newMlaValueEndDotLoadA_safe

def newMlaValueEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    {t : State Carrier // run M newMlaValueEndDotLoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaValueEndDotLoadB,newMlaValueEndDotLoop,newMlaValueEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaValueEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") :
    Safety.traceSafeList M b newMlaValueEndDotLoadB s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaValueEndDotLoadB,newMlaValueEndDotLoop,newMlaValueEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaValueEndDot_b_bound cur x y).trans_le access

theorem newMlaValueEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    (newMlaValueEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_right" =
      some (newMlaValueEndDotInputB s cur) := by
  simp [newMlaValueEndDotLoadBRun,State.setReg]
  rfl

theorem newMlaValueEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    NewMlaValueEndDotReady (newMlaValueEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaValueEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaValueEndDotLoadBRun,State.setReg,h.group]

theorem newMlaValueEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaValueEndDotReady s cur) :
    (newMlaValueEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaValueEndDotLoadB_reg
#axiomsClean newMlaValueEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
