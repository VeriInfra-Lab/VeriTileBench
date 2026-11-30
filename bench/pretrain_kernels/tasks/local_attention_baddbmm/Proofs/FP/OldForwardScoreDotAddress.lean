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


def oldForwardScoreDotHead := oldForwardScoreDot.surfaceBody.take 3
def oldForwardScoreDotLoop :=
  match (oldForwardScoreDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldForwardScoreDot_split : oldForwardScoreDot.surfaceBody=
    oldForwardScoreDotHead ++ [.forRangeDyn "r2_group" (.constNat 0) (.constNat 32) (.constNat 1) oldForwardScoreDotLoop] := rfl

def oldForwardScoreDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
def oldForwardScoreDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 131072) + ((((((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 16384) + (((((cur % 32) * 16384) + (k * 128) + j) % 128) * 128) + (((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128)) / 32768) % 8) * 16384) + (((((cur % 32) * 16384) + (k * 128) + j) % 128) * 128) + (((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128))

theorem oldForwardScoreDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldForwardScoreDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldForwardScoreDotAddrA
  omega

theorem oldForwardScoreDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    oldForwardScoreDotAddrB cur k.val j.val < 262144 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold oldForwardScoreDotAddrB
  omega

def oldForwardScoreDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input0" (oldForwardScoreDotAddrA cur i.1.val i.2.1.val)).read .bf16

def oldForwardScoreDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldForwardScoreDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldForwardScoreDotHead,oldForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldForwardScoreDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldForwardScoreDotHead s := by
  simp [oldForwardScoreDotHead,oldForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldForwardScoreDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r2_row" "r2_col" "r2_lane" (oldForwardScoreDotPrepare M s).val := by
  constructor <;> simp [oldForwardScoreDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldForwardScoreDotLoadA := oldForwardScoreDotLoop.take 1
def oldForwardScoreDotLoadB := (oldForwardScoreDotLoop.drop 1).take 1
def oldForwardScoreDotCompute := oldForwardScoreDotLoop.drop 2

theorem oldForwardScoreDot_parts :
    oldForwardScoreDotLoop=oldForwardScoreDotLoadA++oldForwardScoreDotLoadB++oldForwardScoreDotCompute := rfl

structure OldForwardScoreDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r2_row" "r2_col" "r2_lane" s
  group : s.regs .nat [] "r2_group"=some (fun _=>cur)

def oldForwardScoreDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    {t : State Carrier // run M oldForwardScoreDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldForwardScoreDotLoadA,oldForwardScoreDotLoop,oldForwardScoreDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldForwardScoreDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input0") :
    Safety.traceSafeList M b oldForwardScoreDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldForwardScoreDotLoadA,oldForwardScoreDotLoop,oldForwardScoreDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldForwardScoreDot_a_bound cur x y).trans_le access

theorem oldForwardScoreDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    (oldForwardScoreDotLoadARun M s cur h).val.regs .bf16 [128,128] "r2_left" =
      some (oldForwardScoreDotInputA s cur) := by
  simp [oldForwardScoreDotLoadARun,State.setReg]
  rfl

theorem oldForwardScoreDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    OldForwardScoreDotReady (oldForwardScoreDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldForwardScoreDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldForwardScoreDotLoadARun,State.setReg,h.group]

theorem oldForwardScoreDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    (oldForwardScoreDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldForwardScoreDotLoadA_reg
#axiomsClean oldForwardScoreDotLoadA_safe

def oldForwardScoreDotAddrBExpr : Op .nat [128,128] :=
  match oldForwardScoreDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem oldForwardScoreDot_loadB_code : oldForwardScoreDotLoadB =
    [.assign .bf16 [128,128] "r2_right"
       (.alg (.load .bf16 (.region ⟨"input1"⟩ oldForwardScoreDotAddrBExpr) .none .zero))] := rfl

def oldForwardScoreDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% oldForwardScoreDotAddrBExpr

theorem oldForwardScoreDotAddrB_source :
    oldForwardScoreDotAddrBLayout.source=oldForwardScoreDotAddrBExpr := rfl

def oldForwardScoreDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input1" (oldForwardScoreDotAddrBLayout.values (addressRegisters "r2_group" cur) i)).read .bf16

theorem oldForwardScoreDot_layout_lookup (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    oldForwardScoreDotAddrBLayout.Bound s (addressRegisters "r2_group" cur) := by
  simp [oldForwardScoreDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem oldForwardScoreDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    oldForwardScoreDotAddrBLayout.values (addressRegisters "r2_group" cur) i < 262144 := by
  have v := oldForwardScoreDotAddrBLayout.bounded (addressRegisterBounds "r2_group" 32)
    (addressRegisters "r2_group" cur) (address_register_bound "r2_group" 32 cur inside) i
  have limit : (oldForwardScoreDotAddrBLayout.bounds (addressRegisterBounds "r2_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem oldForwardScoreDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input1"⟩ oldForwardScoreDotAddrBExpr) .none .zero)) s =
      some (oldForwardScoreDotInputB s cur) := by
  rw [←oldForwardScoreDotAddrB_source]
  exact oldForwardScoreDotAddrBLayout.load_bf16 M s _ _ (oldForwardScoreDot_layout_lookup s cur h)

def oldForwardScoreDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    {t : State Carrier // run M oldForwardScoreDotLoadB s=some t} := by
  have hrun := oldForwardScoreDot_loadB_eval M s cur h
  exact ⟨s.setReg "r2_right" .bf16 [128,128] (oldForwardScoreDotInputB s cur),by
    simp only [oldForwardScoreDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem oldForwardScoreDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input1") (inside : cur < 32) :
    Safety.traceSafeList M b oldForwardScoreDotLoadB s := by
  have hrun := oldForwardScoreDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input1"⟩ oldForwardScoreDotAddrBExpr) .none .zero)) := by
    rw [←oldForwardScoreDotAddrB_source]
    exact oldForwardScoreDotAddrBLayout.safe_bf16 M s b _ _ (oldForwardScoreDot_layout_lookup s cur h)
      (fun i=>(oldForwardScoreDot_layout_bound cur inside i).trans_le access)
  simp [oldForwardScoreDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem oldForwardScoreDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    (oldForwardScoreDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r2_right" =
      some (oldForwardScoreDotInputB s cur) := by
  simp [oldForwardScoreDotLoadBRun,State.setReg]

theorem oldForwardScoreDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    OldForwardScoreDotReady (oldForwardScoreDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldForwardScoreDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldForwardScoreDotLoadBRun,State.setReg,h.group]

theorem oldForwardScoreDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldForwardScoreDotReady s cur) :
    (oldForwardScoreDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldForwardScoreDotLoadB_reg
#axiomsClean oldForwardScoreDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
