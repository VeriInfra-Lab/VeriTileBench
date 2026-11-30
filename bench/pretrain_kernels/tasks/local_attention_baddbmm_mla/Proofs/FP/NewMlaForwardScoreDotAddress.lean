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


def newMlaForwardScoreDotHead := newMlaForwardScoreDot.surfaceBody.take 3
def newMlaForwardScoreDotLoop :=
  match (newMlaForwardScoreDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newMlaForwardScoreDot_split : newMlaForwardScoreDot.surfaceBody=
    newMlaForwardScoreDotHead ++ [.forRangeDyn "r0_group" (.constNat 0) (.constNat 8) (.constNat 1) newMlaForwardScoreDotLoop] := rfl

def newMlaForwardScoreDotAddrA (cur i k : Nat) := (((((((cur % 8) * 24576) + (i * 192) + k) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (i * 192) + k) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (i * 192) + k) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (i * 192) + k) % 192))
def newMlaForwardScoreDotAddrB (cur k j : Nat) := (((((((cur % 8) * 24576) + (j * 192) + k) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (j * 192) + k) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (j * 192) + k) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (j * 192) + k) % 192))

theorem newMlaForwardScoreDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 192) :
    newMlaForwardScoreDotAddrA cur i.val k.val < 196608 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newMlaForwardScoreDotAddrA
  omega

theorem newMlaForwardScoreDot_b_bound (cur : Nat) (k : Fin 192) (j : Fin 128) :
    newMlaForwardScoreDotAddrB cur k.val j.val < 196608 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newMlaForwardScoreDotAddrB
  omega

def newMlaForwardScoreDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,192] :=
  fun i=>(s.mem "input0" (newMlaForwardScoreDotAddrA cur i.1.val i.2.1.val)).read .bf16

def newMlaForwardScoreDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newMlaForwardScoreDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaForwardScoreDotHead,newMlaForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newMlaForwardScoreDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newMlaForwardScoreDotHead s := by
  simp [newMlaForwardScoreDotHead,newMlaForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newMlaForwardScoreDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 192 "r0_row" "r0_col" "r0_lane" (newMlaForwardScoreDotPrepare M s).val := by
  constructor <;> simp [newMlaForwardScoreDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newMlaForwardScoreDotLoadA := newMlaForwardScoreDotLoop.take 1
def newMlaForwardScoreDotLoadB := (newMlaForwardScoreDotLoop.drop 1).take 1
def newMlaForwardScoreDotCompute := newMlaForwardScoreDotLoop.drop 2

theorem newMlaForwardScoreDot_parts :
    newMlaForwardScoreDotLoop=newMlaForwardScoreDotLoadA++newMlaForwardScoreDotLoadB++newMlaForwardScoreDotCompute := rfl

structure NewMlaForwardScoreDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 192 "r0_row" "r0_col" "r0_lane" s
  group : s.regs .nat [] "r0_group"=some (fun _=>cur)

def newMlaForwardScoreDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    {t : State Carrier // run M newMlaForwardScoreDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaForwardScoreDotLoadA,newMlaForwardScoreDotLoop,newMlaForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaForwardScoreDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input0") :
    Safety.traceSafeList M b newMlaForwardScoreDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaForwardScoreDotLoadA,newMlaForwardScoreDotLoop,newMlaForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaForwardScoreDot_a_bound cur x y).trans_le access

theorem newMlaForwardScoreDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    (newMlaForwardScoreDotLoadARun M s cur h).val.regs .bf16 [128,192] "r0_left" =
      some (newMlaForwardScoreDotInputA s cur) := by
  simp [newMlaForwardScoreDotLoadARun,State.setReg]
  rfl

theorem newMlaForwardScoreDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    NewMlaForwardScoreDotReady (newMlaForwardScoreDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaForwardScoreDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaForwardScoreDotLoadARun,State.setReg,h.group]

theorem newMlaForwardScoreDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    (newMlaForwardScoreDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaForwardScoreDotLoadA_reg
#axiomsClean newMlaForwardScoreDotLoadA_safe

def newMlaForwardScoreDotAddrBExpr : Op .nat [192,128] :=
  match newMlaForwardScoreDotLoadB with
  | [.assign .bf16 [192,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [192,128] (.constNat 0)

theorem newMlaForwardScoreDot_loadB_code : newMlaForwardScoreDotLoadB =
    [.assign .bf16 [192,128] "r0_right"
       (.alg (.load .bf16 (.region ⟨"input1"⟩ newMlaForwardScoreDotAddrBExpr) .none .zero))] := rfl

def newMlaForwardScoreDotAddrBLayout : NatLayout [192,128] :=
  nat_layout% newMlaForwardScoreDotAddrBExpr

theorem newMlaForwardScoreDotAddrB_source :
    newMlaForwardScoreDotAddrBLayout.source=newMlaForwardScoreDotAddrBExpr := rfl

def newMlaForwardScoreDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [192,128] :=
  fun i=>(s.mem "input1" (newMlaForwardScoreDotAddrBLayout.values (addressRegisters "r0_group" cur) i)).read .bf16

theorem newMlaForwardScoreDot_layout_lookup (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    newMlaForwardScoreDotAddrBLayout.Bound s (addressRegisters "r0_group" cur) := by
  simp [newMlaForwardScoreDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem newMlaForwardScoreDot_layout_bound (cur : Nat) (inside : cur < 8) (i : TileIndex [192,128]) :
    newMlaForwardScoreDotAddrBLayout.values (addressRegisters "r0_group" cur) i < 196608 := by
  have v := newMlaForwardScoreDotAddrBLayout.bounded (addressRegisterBounds "r0_group" 8)
    (addressRegisters "r0_group" cur) (address_register_bound "r0_group" 8 cur inside) i
  have limit : (newMlaForwardScoreDotAddrBLayout.bounds (addressRegisterBounds "r0_group" 8)).hi < 196608 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem newMlaForwardScoreDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input1"⟩ newMlaForwardScoreDotAddrBExpr) .none .zero)) s =
      some (newMlaForwardScoreDotInputB s cur) := by
  rw [←newMlaForwardScoreDotAddrB_source]
  exact newMlaForwardScoreDotAddrBLayout.load_bf16 M s _ _ (newMlaForwardScoreDot_layout_lookup s cur h)

def newMlaForwardScoreDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    {t : State Carrier // run M newMlaForwardScoreDotLoadB s=some t} := by
  have hrun := newMlaForwardScoreDot_loadB_eval M s cur h
  exact ⟨s.setReg "r0_right" .bf16 [192,128] (newMlaForwardScoreDotInputB s cur),by
    simp only [newMlaForwardScoreDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem newMlaForwardScoreDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input1") (inside : cur < 8) :
    Safety.traceSafeList M b newMlaForwardScoreDotLoadB s := by
  have hrun := newMlaForwardScoreDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input1"⟩ newMlaForwardScoreDotAddrBExpr) .none .zero)) := by
    rw [←newMlaForwardScoreDotAddrB_source]
    exact newMlaForwardScoreDotAddrBLayout.safe_bf16 M s b _ _ (newMlaForwardScoreDot_layout_lookup s cur h)
      (fun i=>(newMlaForwardScoreDot_layout_bound cur inside i).trans_le access)
  simp [newMlaForwardScoreDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem newMlaForwardScoreDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    (newMlaForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [192,128] "r0_right" =
      some (newMlaForwardScoreDotInputB s cur) := by
  simp [newMlaForwardScoreDotLoadBRun,State.setReg]

theorem newMlaForwardScoreDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    NewMlaForwardScoreDotReady (newMlaForwardScoreDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaForwardScoreDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaForwardScoreDotLoadBRun,State.setReg,h.group]

theorem newMlaForwardScoreDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardScoreDotReady s cur) :
    (newMlaForwardScoreDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaForwardScoreDotLoadB_reg
#axiomsClean newMlaForwardScoreDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
