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


def oldMlaForwardEndDotHead := oldMlaForwardEndDot.surfaceBody.take 3
def oldMlaForwardEndDotLoop :=
  match (oldMlaForwardEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldMlaForwardEndDot_split : oldMlaForwardEndDot.surfaceBody=
    oldMlaForwardEndDotHead ++ [.forRangeDyn "r8_group" (.constNat 0) (.constNat 8) (.constNat 1) oldMlaForwardEndDotLoop] := rfl

def oldMlaForwardEndDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def oldMlaForwardEndDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem oldMlaForwardEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldMlaForwardEndDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldMlaForwardEndDotAddrA
  omega

theorem oldMlaForwardEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldMlaForwardEndDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldMlaForwardEndDotAddrB
  omega

def oldMlaForwardEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vto_copy_1" (oldMlaForwardEndDotAddrA cur i.1.val i.2.1.val)).read .bf16

def oldMlaForwardEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldMlaForwardEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardEndDotHead,oldMlaForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldMlaForwardEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldMlaForwardEndDotHead s := by
  simp [oldMlaForwardEndDotHead,oldMlaForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldMlaForwardEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (oldMlaForwardEndDotPrepare M s).val := by
  constructor <;> simp [oldMlaForwardEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldMlaForwardEndDotLoadA := oldMlaForwardEndDotLoop.take 1
def oldMlaForwardEndDotLoadB := (oldMlaForwardEndDotLoop.drop 1).take 1
def oldMlaForwardEndDotCompute := oldMlaForwardEndDotLoop.drop 2

theorem oldMlaForwardEndDot_parts :
    oldMlaForwardEndDotLoop=oldMlaForwardEndDotLoadA++oldMlaForwardEndDotLoadB++oldMlaForwardEndDotCompute := rfl

structure OldMlaForwardEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group"=some (fun _=>cur)

def oldMlaForwardEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    {t : State Carrier // run M oldMlaForwardEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardEndDotLoadA,oldMlaForwardEndDotLoop,oldMlaForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldMlaForwardEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "vto_copy_1") :
    Safety.traceSafeList M b oldMlaForwardEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldMlaForwardEndDotLoadA,oldMlaForwardEndDotLoop,oldMlaForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldMlaForwardEndDot_a_bound cur x y).trans_le access

theorem oldMlaForwardEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    (oldMlaForwardEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r8_left" =
      some (oldMlaForwardEndDotInputA s cur) := by
  simp [oldMlaForwardEndDotLoadARun,State.setReg]
  rfl

theorem oldMlaForwardEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    OldMlaForwardEndDotReady (oldMlaForwardEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaForwardEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaForwardEndDotLoadARun,State.setReg,h.group]

theorem oldMlaForwardEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    (oldMlaForwardEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaForwardEndDotLoadA_reg
#axiomsClean oldMlaForwardEndDotLoadA_safe

def oldMlaForwardEndDotAddrBExpr : Op .nat [128,128] :=
  match oldMlaForwardEndDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem oldMlaForwardEndDot_loadB_code : oldMlaForwardEndDotLoadB =
    [.assign .bf16 [128,128] "r8_right"
       (.alg (.load .bf16 (.region ⟨"input2"⟩ oldMlaForwardEndDotAddrBExpr) .none .zero))] := rfl

def oldMlaForwardEndDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% oldMlaForwardEndDotAddrBExpr

theorem oldMlaForwardEndDotAddrB_source :
    oldMlaForwardEndDotAddrBLayout.source=oldMlaForwardEndDotAddrBExpr := rfl

def oldMlaForwardEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (oldMlaForwardEndDotAddrBLayout.values (addressRegisters "r8_group" cur) i)).read .bf16

theorem oldMlaForwardEndDot_layout_lookup (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    oldMlaForwardEndDotAddrBLayout.Bound s (addressRegisters "r8_group" cur) := by
  simp [oldMlaForwardEndDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem oldMlaForwardEndDot_layout_bound (cur : Nat) (inside : cur < 8) (i : TileIndex [128,128]) :
    oldMlaForwardEndDotAddrBLayout.values (addressRegisters "r8_group" cur) i < 131072 := by
  have v := oldMlaForwardEndDotAddrBLayout.bounded (addressRegisterBounds "r8_group" 8)
    (addressRegisters "r8_group" cur) (address_register_bound "r8_group" 8 cur inside) i
  have limit : (oldMlaForwardEndDotAddrBLayout.bounds (addressRegisterBounds "r8_group" 8)).hi < 131072 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem oldMlaForwardEndDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input2"⟩ oldMlaForwardEndDotAddrBExpr) .none .zero)) s =
      some (oldMlaForwardEndDotInputB s cur) := by
  rw [←oldMlaForwardEndDotAddrB_source]
  exact oldMlaForwardEndDotAddrBLayout.load_bf16 M s _ _ (oldMlaForwardEndDot_layout_lookup s cur h)

def oldMlaForwardEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    {t : State Carrier // run M oldMlaForwardEndDotLoadB s=some t} := by
  have hrun := oldMlaForwardEndDot_loadB_eval M s cur h
  exact ⟨s.setReg "r8_right" .bf16 [128,128] (oldMlaForwardEndDotInputB s cur),by
    simp only [oldMlaForwardEndDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem oldMlaForwardEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") (inside : cur < 8) :
    Safety.traceSafeList M b oldMlaForwardEndDotLoadB s := by
  have hrun := oldMlaForwardEndDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input2"⟩ oldMlaForwardEndDotAddrBExpr) .none .zero)) := by
    rw [←oldMlaForwardEndDotAddrB_source]
    exact oldMlaForwardEndDotAddrBLayout.safe_bf16 M s b _ _ (oldMlaForwardEndDot_layout_lookup s cur h)
      (fun i=>(oldMlaForwardEndDot_layout_bound cur inside i).trans_le access)
  simp [oldMlaForwardEndDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem oldMlaForwardEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    (oldMlaForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_right" =
      some (oldMlaForwardEndDotInputB s cur) := by
  simp [oldMlaForwardEndDotLoadBRun,State.setReg]

theorem oldMlaForwardEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    OldMlaForwardEndDotReady (oldMlaForwardEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldMlaForwardEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldMlaForwardEndDotLoadBRun,State.setReg,h.group]

theorem oldMlaForwardEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldMlaForwardEndDotReady s cur) :
    (oldMlaForwardEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldMlaForwardEndDotLoadB_reg
#axiomsClean oldMlaForwardEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
