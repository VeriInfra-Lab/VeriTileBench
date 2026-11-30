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


def oldMlaForwardScoreDotHead := oldMlaForwardScoreDot.surfaceBody.take 3
def oldMlaForwardScoreDotLoop :=
  match (oldMlaForwardScoreDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldMlaForwardScoreDot_split : oldMlaForwardScoreDot.surfaceBody=
    oldMlaForwardScoreDotHead ++ [.forRangeDyn "r2_group" (.constNat 0) (.constNat 8) (.constNat 1) oldMlaForwardScoreDotLoop] := rfl

def oldMlaForwardScoreDotAddrA (cur i k : Nat) := (((((((cur % 8) * 24576) + (i * 192) + k) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (i * 192) + k) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (i * 192) + k) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (i * 192) + k) % 192))
def oldMlaForwardScoreDotAddrB (cur k j : Nat) := (((((((cur % 8) * 24576) + (k * 128) + j) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (k * 128) + j) / 24576) % 4) * 24576) + (((((cur % 8) * 24576) + (k * 128) + j) % 128) * 192) + (((((cur % 8) * 24576) + (k * 128) + j) / 128) % 192))

theorem oldMlaForwardScoreDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 192) :
    oldMlaForwardScoreDotAddrA cur i.val k.val < 196608 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldMlaForwardScoreDotAddrA
  omega

theorem oldMlaForwardScoreDot_b_bound (cur : Nat) (k : Fin 192) (j : Fin 128) :
    oldMlaForwardScoreDotAddrB cur k.val j.val < 196608 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldMlaForwardScoreDotAddrB
  omega

def oldMlaForwardScoreDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,192] :=
  fun i=>(s.mem "input0" (oldMlaForwardScoreDotAddrA cur i.1.val i.2.1.val)).read .bf16

def oldMlaForwardScoreDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldMlaForwardScoreDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardScoreDotHead,oldMlaForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldMlaForwardScoreDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldMlaForwardScoreDotHead s := by
  simp [oldMlaForwardScoreDotHead,oldMlaForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldMlaForwardScoreDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 192 "r2_row" "r2_col" "r2_lane" (oldMlaForwardScoreDotPrepare M s).val := by
  constructor <;> simp [oldMlaForwardScoreDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldMlaForwardScoreDotLoadA := oldMlaForwardScoreDotLoop.take 1
def oldMlaForwardScoreDotLoadB := (oldMlaForwardScoreDotLoop.drop 1).take 1
def oldMlaForwardScoreDotCompute := oldMlaForwardScoreDotLoop.drop 2

theorem oldMlaForwardScoreDot_parts :
    oldMlaForwardScoreDotLoop=oldMlaForwardScoreDotLoadA++oldMlaForwardScoreDotLoadB++oldMlaForwardScoreDotCompute := rfl

structure OldMlaForwardScoreDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 192 "r2_row" "r2_col" "r2_lane" s
  group : s.regs .nat [] "r2_group"=some (fun _=>cur)

def oldMlaForwardScoreDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    {t : State Carrier // run M oldMlaForwardScoreDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardScoreDotLoadA,oldMlaForwardScoreDotLoop,oldMlaForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaForwardScoreDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input0") :
    Safety.traceSafeList M b oldMlaForwardScoreDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaForwardScoreDotLoadA,oldMlaForwardScoreDotLoop,oldMlaForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaForwardScoreDot_a_bound cur x y).trans_le access

theorem oldMlaForwardScoreDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    (oldMlaForwardScoreDotLoadARun M s cur h).val.regs .bf16 [128,192] "r2_left" =
      some (oldMlaForwardScoreDotInputA s cur) := by
  simp [oldMlaForwardScoreDotLoadARun,State.setReg]
  rfl

theorem oldMlaForwardScoreDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    OldMlaForwardScoreDotReady (oldMlaForwardScoreDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaForwardScoreDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaForwardScoreDotLoadARun,State.setReg,h.group]

theorem oldMlaForwardScoreDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    (oldMlaForwardScoreDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaForwardScoreDotLoadA_reg
#axiomsClean oldMlaForwardScoreDotLoadA_safe

def oldMlaForwardScoreDotAddrBExpr : Op .nat [192,128] :=
  match oldMlaForwardScoreDotLoadB with
  | [.assign .bf16 [192,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [192,128] (.constNat 0)

theorem oldMlaForwardScoreDot_loadB_code : oldMlaForwardScoreDotLoadB =
    [.assign .bf16 [192,128] "r2_right"
       (.alg (.load .bf16 (.region ⟨"input1"⟩ oldMlaForwardScoreDotAddrBExpr) .none .zero))] := rfl

def oldMlaForwardScoreDotAddrBLayout : NatLayout [192,128] :=
  nat_layout% oldMlaForwardScoreDotAddrBExpr

theorem oldMlaForwardScoreDotAddrB_source :
    oldMlaForwardScoreDotAddrBLayout.source=oldMlaForwardScoreDotAddrBExpr := rfl

def oldMlaForwardScoreDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [192,128] :=
  fun i=>(s.mem "input1" (oldMlaForwardScoreDotAddrBLayout.values (addressRegisters "r2_group" cur) i)).read .bf16

theorem oldMlaForwardScoreDot_layout_lookup (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    oldMlaForwardScoreDotAddrBLayout.Bound s (addressRegisters "r2_group" cur) := by
  simp [oldMlaForwardScoreDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem oldMlaForwardScoreDot_layout_bound (cur : Nat) (inside : cur < 8) (i : TileIndex [192,128]) :
    oldMlaForwardScoreDotAddrBLayout.values (addressRegisters "r2_group" cur) i < 196608 := by
  have v := oldMlaForwardScoreDotAddrBLayout.bounded (addressRegisterBounds "r2_group" 8)
    (addressRegisters "r2_group" cur) (address_register_bound "r2_group" 8 cur inside) i
  have limit : (oldMlaForwardScoreDotAddrBLayout.bounds (addressRegisterBounds "r2_group" 8)).hi < 196608 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem oldMlaForwardScoreDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input1"⟩ oldMlaForwardScoreDotAddrBExpr) .none .zero)) s =
      some (oldMlaForwardScoreDotInputB s cur) := by
  rw [←oldMlaForwardScoreDotAddrB_source]
  exact oldMlaForwardScoreDotAddrBLayout.load_bf16 M s _ _ (oldMlaForwardScoreDot_layout_lookup s cur h)

def oldMlaForwardScoreDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    {t : State Carrier // run M oldMlaForwardScoreDotLoadB s=some t} := by
  have hrun := oldMlaForwardScoreDot_loadB_eval M s cur h
  exact ⟨s.setReg "r2_right" .bf16 [192,128] (oldMlaForwardScoreDotInputB s cur),by
    simp only [oldMlaForwardScoreDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem oldMlaForwardScoreDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 196608≤b "input1") (inside : cur < 8) :
    Safety.traceSafeList M b oldMlaForwardScoreDotLoadB s := by
  have hrun := oldMlaForwardScoreDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input1"⟩ oldMlaForwardScoreDotAddrBExpr) .none .zero)) := by
    rw [←oldMlaForwardScoreDotAddrB_source]
    exact oldMlaForwardScoreDotAddrBLayout.safe_bf16 M s b _ _ (oldMlaForwardScoreDot_layout_lookup s cur h)
      (fun i=>(oldMlaForwardScoreDot_layout_bound cur inside i).trans_le access)
  simp [oldMlaForwardScoreDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem oldMlaForwardScoreDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    (oldMlaForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [192,128] "r2_right" =
      some (oldMlaForwardScoreDotInputB s cur) := by
  simp [oldMlaForwardScoreDotLoadBRun,State.setReg]

theorem oldMlaForwardScoreDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    OldMlaForwardScoreDotReady (oldMlaForwardScoreDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaForwardScoreDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaForwardScoreDotLoadBRun,State.setReg,h.group]

theorem oldMlaForwardScoreDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardScoreDotReady s cur) :
    (oldMlaForwardScoreDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaForwardScoreDotLoadB_reg
#axiomsClean oldMlaForwardScoreDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
