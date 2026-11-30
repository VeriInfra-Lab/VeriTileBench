import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.DotBase
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.LayoutBounds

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


def newForwardScoreDotHead := newForwardScoreDot.surfaceBody.take 3
def newForwardScoreDotLoop :=
  match (newForwardScoreDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newForwardScoreDot_split : newForwardScoreDot.surfaceBody=
    newForwardScoreDotHead ++ [.forRangeDyn "r0_group" (.constNat 0) (.constNat 32) (.constNat 1) newForwardScoreDotLoop] := rfl

def newForwardScoreDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
def newForwardScoreDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (j * 128) + k) / 262144) % 2) * 131072) + ((((((((((cur % 32) * 16384) + (j * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (j * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (j * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (j * 128) + k) % 128)) / 32768) % 8) * 16384) + ((((((cur % 32) * 16384) + (j * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (j * 128) + k) % 128))

theorem newForwardScoreDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newForwardScoreDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newForwardScoreDotAddrA
  omega

theorem newForwardScoreDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newForwardScoreDotAddrB cur k.val j.val < 262144 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newForwardScoreDotAddrB
  omega

def newForwardScoreDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input0" (newForwardScoreDotAddrA cur i.1.val i.2.1.val)).read .bf16

def newForwardScoreDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newForwardScoreDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newForwardScoreDotHead,newForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newForwardScoreDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newForwardScoreDotHead s := by
  simp [newForwardScoreDotHead,newForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newForwardScoreDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r0_row" "r0_col" "r0_lane" (newForwardScoreDotPrepare M s).val := by
  constructor <;> simp [newForwardScoreDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newForwardScoreDotLoadA := newForwardScoreDotLoop.take 1
def newForwardScoreDotLoadB := (newForwardScoreDotLoop.drop 1).take 1
def newForwardScoreDotCompute := newForwardScoreDotLoop.drop 2

theorem newForwardScoreDot_parts :
    newForwardScoreDotLoop=newForwardScoreDotLoadA++newForwardScoreDotLoadB++newForwardScoreDotCompute := rfl

structure NewForwardScoreDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r0_row" "r0_col" "r0_lane" s
  group : s.regs .nat [] "r0_group"=some (fun _=>cur)

def newForwardScoreDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    {t : State Carrier // run M newForwardScoreDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newForwardScoreDotLoadA,newForwardScoreDotLoop,newForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newForwardScoreDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input0") :
    Safety.traceSafeList M b newForwardScoreDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newForwardScoreDotLoadA,newForwardScoreDotLoop,newForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newForwardScoreDot_a_bound cur x y).trans_le access

theorem newForwardScoreDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    (newForwardScoreDotLoadARun M s cur h).val.regs .bf16 [128,128] "r0_left" =
      some (newForwardScoreDotInputA s cur) := by
  simp [newForwardScoreDotLoadARun,State.setReg]
  rfl

theorem newForwardScoreDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    NewForwardScoreDotReady (newForwardScoreDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newForwardScoreDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newForwardScoreDotLoadARun,State.setReg,h.group]

theorem newForwardScoreDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    (newForwardScoreDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newForwardScoreDotLoadA_reg
#axiomsClean newForwardScoreDotLoadA_safe

def newForwardScoreDotAddrBExpr : Op .nat [128,128] :=
  match newForwardScoreDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem newForwardScoreDot_loadB_code : newForwardScoreDotLoadB =
    [.assign .bf16 [128,128] "r0_right"
       (.alg (.load .bf16 (.region ⟨"input1"⟩ newForwardScoreDotAddrBExpr) .none .zero))] := rfl

def newForwardScoreDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% newForwardScoreDotAddrBExpr

theorem newForwardScoreDotAddrB_source :
    newForwardScoreDotAddrBLayout.source=newForwardScoreDotAddrBExpr := rfl

def newForwardScoreDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input1" (newForwardScoreDotAddrBLayout.values (addressRegisters "r0_group" cur) i)).read .bf16

theorem newForwardScoreDot_layout_lookup (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    newForwardScoreDotAddrBLayout.Bound s (addressRegisters "r0_group" cur) := by
  simp [newForwardScoreDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem newForwardScoreDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    newForwardScoreDotAddrBLayout.values (addressRegisters "r0_group" cur) i < 262144 := by
  have v := newForwardScoreDotAddrBLayout.bounded (addressRegisterBounds "r0_group" 32)
    (addressRegisters "r0_group" cur) (address_register_bound "r0_group" 32 cur inside) i
  have limit : (newForwardScoreDotAddrBLayout.bounds (addressRegisterBounds "r0_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem newForwardScoreDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input1"⟩ newForwardScoreDotAddrBExpr) .none .zero)) s =
      some (newForwardScoreDotInputB s cur) := by
  rw [←newForwardScoreDotAddrB_source]
  exact newForwardScoreDotAddrBLayout.load_bf16 M s _ _ (newForwardScoreDot_layout_lookup s cur h)

def newForwardScoreDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    {t : State Carrier // run M newForwardScoreDotLoadB s=some t} := by
  have hrun := newForwardScoreDot_loadB_eval M s cur h
  exact ⟨s.setReg "r0_right" .bf16 [128,128] (newForwardScoreDotInputB s cur),by
    simp only [newForwardScoreDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem newForwardScoreDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input1") (inside : cur < 32) :
    Safety.traceSafeList M b newForwardScoreDotLoadB s := by
  have hrun := newForwardScoreDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input1"⟩ newForwardScoreDotAddrBExpr) .none .zero)) := by
    rw [←newForwardScoreDotAddrB_source]
    exact newForwardScoreDotAddrBLayout.safe_bf16 M s b _ _ (newForwardScoreDot_layout_lookup s cur h)
      (fun i=>(newForwardScoreDot_layout_bound cur inside i).trans_le access)
  simp [newForwardScoreDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem newForwardScoreDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    (newForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r0_right" =
      some (newForwardScoreDotInputB s cur) := by
  simp [newForwardScoreDotLoadBRun,State.setReg]

theorem newForwardScoreDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    NewForwardScoreDotReady (newForwardScoreDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newForwardScoreDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newForwardScoreDotLoadBRun,State.setReg,h.group]

theorem newForwardScoreDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardScoreDotReady s cur) :
    (newForwardScoreDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newForwardScoreDotLoadB_reg
#axiomsClean newForwardScoreDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
