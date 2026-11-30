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


def oldForwardEndDotHead := oldForwardEndDot.surfaceBody.take 3
def oldForwardEndDotLoop :=
  match (oldForwardEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldForwardEndDot_split : oldForwardEndDot.surfaceBody=
    oldForwardEndDotHead ++ [.forRangeDyn "r8_group" (.constNat 0) (.constNat 32) (.constNat 1) oldForwardEndDotLoop] := rfl

def oldForwardEndDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
def oldForwardEndDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 131072) + ((((((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128)) / 32768) % 8) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128))

theorem oldForwardEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldForwardEndDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldForwardEndDotAddrA
  omega

theorem oldForwardEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldForwardEndDotAddrB cur k.val j.val < 262144 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldForwardEndDotAddrB
  omega

def oldForwardEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vto_copy_1" (oldForwardEndDotAddrA cur i.1.val i.2.1.val)).read .bf16

def oldForwardEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldForwardEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldForwardEndDotHead,oldForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldForwardEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldForwardEndDotHead s := by
  simp [oldForwardEndDotHead,oldForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldForwardEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (oldForwardEndDotPrepare M s).val := by
  constructor <;> simp [oldForwardEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldForwardEndDotLoadA := oldForwardEndDotLoop.take 1
def oldForwardEndDotLoadB := (oldForwardEndDotLoop.drop 1).take 1
def oldForwardEndDotCompute := oldForwardEndDotLoop.drop 2

theorem oldForwardEndDot_parts :
    oldForwardEndDotLoop=oldForwardEndDotLoadA++oldForwardEndDotLoadB++oldForwardEndDotCompute := rfl

structure OldForwardEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group"=some (fun _=>cur)

def oldForwardEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    {t : State Carrier // run M oldForwardEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldForwardEndDotLoadA,oldForwardEndDotLoop,oldForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldForwardEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "vto_copy_1") :
    Safety.traceSafeList M b oldForwardEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldForwardEndDotLoadA,oldForwardEndDotLoop,oldForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldForwardEndDot_a_bound cur x y).trans_le access

theorem oldForwardEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    (oldForwardEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r8_left" =
      some (oldForwardEndDotInputA s cur) := by
  simp [oldForwardEndDotLoadARun,State.setReg]
  rfl

theorem oldForwardEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    OldForwardEndDotReady (oldForwardEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldForwardEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldForwardEndDotLoadARun,State.setReg,h.group]

theorem oldForwardEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    (oldForwardEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldForwardEndDotLoadA_reg
#axiomsClean oldForwardEndDotLoadA_safe

def oldForwardEndDotAddrBExpr : Op .nat [128,128] :=
  match oldForwardEndDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem oldForwardEndDot_loadB_code : oldForwardEndDotLoadB =
    [.assign .bf16 [128,128] "r8_right"
       (.alg (.load .bf16 (.region ⟨"input2"⟩ oldForwardEndDotAddrBExpr) .none .zero))] := rfl

def oldForwardEndDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% oldForwardEndDotAddrBExpr

theorem oldForwardEndDotAddrB_source :
    oldForwardEndDotAddrBLayout.source=oldForwardEndDotAddrBExpr := rfl

def oldForwardEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (oldForwardEndDotAddrBLayout.values (addressRegisters "r8_group" cur) i)).read .bf16

theorem oldForwardEndDot_layout_lookup (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    oldForwardEndDotAddrBLayout.Bound s (addressRegisters "r8_group" cur) := by
  simp [oldForwardEndDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem oldForwardEndDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    oldForwardEndDotAddrBLayout.values (addressRegisters "r8_group" cur) i < 262144 := by
  have v := oldForwardEndDotAddrBLayout.bounded (addressRegisterBounds "r8_group" 32)
    (addressRegisters "r8_group" cur) (address_register_bound "r8_group" 32 cur inside) i
  have limit : (oldForwardEndDotAddrBLayout.bounds (addressRegisterBounds "r8_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem oldForwardEndDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input2"⟩ oldForwardEndDotAddrBExpr) .none .zero)) s =
      some (oldForwardEndDotInputB s cur) := by
  rw [←oldForwardEndDotAddrB_source]
  exact oldForwardEndDotAddrBLayout.load_bf16 M s _ _ (oldForwardEndDot_layout_lookup s cur h)

def oldForwardEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    {t : State Carrier // run M oldForwardEndDotLoadB s=some t} := by
  have hrun := oldForwardEndDot_loadB_eval M s cur h
  exact ⟨s.setReg "r8_right" .bf16 [128,128] (oldForwardEndDotInputB s cur),by
    simp only [oldForwardEndDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem oldForwardEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input2") (inside : cur < 32) :
    Safety.traceSafeList M b oldForwardEndDotLoadB s := by
  have hrun := oldForwardEndDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input2"⟩ oldForwardEndDotAddrBExpr) .none .zero)) := by
    rw [←oldForwardEndDotAddrB_source]
    exact oldForwardEndDotAddrBLayout.safe_bf16 M s b _ _ (oldForwardEndDot_layout_lookup s cur h)
      (fun i=>(oldForwardEndDot_layout_bound cur inside i).trans_le access)
  simp [oldForwardEndDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem oldForwardEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    (oldForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r8_right" =
      some (oldForwardEndDotInputB s cur) := by
  simp [oldForwardEndDotLoadBRun,State.setReg]

theorem oldForwardEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    OldForwardEndDotReady (oldForwardEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldForwardEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldForwardEndDotLoadBRun,State.setReg,h.group]

theorem oldForwardEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardEndDotReady s cur) :
    (oldForwardEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldForwardEndDotLoadB_reg
#axiomsClean oldForwardEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
