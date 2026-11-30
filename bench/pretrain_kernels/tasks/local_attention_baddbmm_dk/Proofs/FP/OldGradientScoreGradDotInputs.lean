import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.LayoutBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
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


def oldGradientScoreGradDotHead := oldGradientScoreGradDot.surfaceBody.take 3
def oldGradientScoreGradDotLoop :=
  match (oldGradientScoreGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldGradientScoreGradDot_split : oldGradientScoreGradDot.surfaceBody=
    oldGradientScoreGradDotHead ++ [.forRangeDyn "r7_group" (.constNat 0) (.constNat 32) (.constNat 1) oldGradientScoreGradDotLoop] := rfl

def oldGradientScoreGradDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 2048) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
theorem oldGradientScoreGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldGradientScoreGradDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldGradientScoreGradDotAddrA
  omega

def oldGradientScoreGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input3" (oldGradientScoreGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldGradientScoreGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldGradientScoreGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldGradientScoreGradDotHead,oldGradientScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldGradientScoreGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldGradientScoreGradDotHead s := by
  simp [oldGradientScoreGradDotHead,oldGradientScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldGradientScoreGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r7_row" "r7_col" "r7_lane" (oldGradientScoreGradDotPrepare M s).val := by
  constructor <;> simp [oldGradientScoreGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldGradientScoreGradDotLoadA := oldGradientScoreGradDotLoop.take 1
def oldGradientScoreGradDotLoadB := (oldGradientScoreGradDotLoop.drop 1).take 1
def oldGradientScoreGradDotCompute := oldGradientScoreGradDotLoop.drop 2

theorem oldGradientScoreGradDot_parts :
    oldGradientScoreGradDotLoop=oldGradientScoreGradDotLoadA++oldGradientScoreGradDotLoadB++oldGradientScoreGradDotCompute := rfl

structure OldGradientScoreGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r7_row" "r7_col" "r7_lane" s
  group : s.regs .nat [] "r7_group"=some (fun _=>cur)

def oldGradientScoreGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    {t : State Carrier // run M oldGradientScoreGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldGradientScoreGradDotLoadA,oldGradientScoreGradDotLoop,oldGradientScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldGradientScoreGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input3") :
    Safety.traceSafeList M b oldGradientScoreGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldGradientScoreGradDotLoadA,oldGradientScoreGradDotLoop,oldGradientScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldGradientScoreGradDot_a_bound cur x y).trans_le access

theorem oldGradientScoreGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    (oldGradientScoreGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r7_left" =
      some (oldGradientScoreGradDotInputA s cur) := by
  simp [oldGradientScoreGradDotLoadARun,State.setReg]
  rfl

theorem oldGradientScoreGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    OldGradientScoreGradDotReady (oldGradientScoreGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldGradientScoreGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldGradientScoreGradDotLoadARun,State.setReg,h.group]

theorem oldGradientScoreGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    (oldGradientScoreGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldGradientScoreGradDotLoadA_reg
#axiomsClean oldGradientScoreGradDotLoadA_safe

def oldGradientScoreGradDotAddrBExpr : Op .nat [128,128] :=
  match oldGradientScoreGradDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem oldGradientScoreGradDot_loadB_code : oldGradientScoreGradDotLoadB =
    [.assign .bf16 [128,128] "r7_right"
       (.alg (.load .bf16 (.region ⟨"input2"⟩ oldGradientScoreGradDotAddrBExpr) .none .zero))] := rfl

def oldGradientScoreGradDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% oldGradientScoreGradDotAddrBExpr

theorem oldGradientScoreGradDotAddrB_source :
    oldGradientScoreGradDotAddrBLayout.source=oldGradientScoreGradDotAddrBExpr := rfl

def oldGradientScoreGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (oldGradientScoreGradDotAddrBLayout.values (addressRegisters "r7_group" cur) i)).read .bf16

theorem oldGradientScoreGradDot_layout_lookup (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    oldGradientScoreGradDotAddrBLayout.Bound s (addressRegisters "r7_group" cur) := by
  simp [oldGradientScoreGradDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem oldGradientScoreGradDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    oldGradientScoreGradDotAddrBLayout.values (addressRegisters "r7_group" cur) i < 262144 := by
  have v := oldGradientScoreGradDotAddrBLayout.bounded (addressRegisterBounds "r7_group" 32)
    (addressRegisters "r7_group" cur) (address_register_bound "r7_group" 32 cur inside) i
  have limit : (oldGradientScoreGradDotAddrBLayout.bounds (addressRegisterBounds "r7_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem oldGradientScoreGradDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input2"⟩ oldGradientScoreGradDotAddrBExpr) .none .zero)) s =
      some (oldGradientScoreGradDotInputB s cur) := by
  rw [←oldGradientScoreGradDotAddrB_source]
  exact oldGradientScoreGradDotAddrBLayout.load_bf16 M s _ _ (oldGradientScoreGradDot_layout_lookup s cur h)

def oldGradientScoreGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    {t : State Carrier // run M oldGradientScoreGradDotLoadB s=some t} := by
  have hrun := oldGradientScoreGradDot_loadB_eval M s cur h
  exact ⟨s.setReg "r7_right" .bf16 [128,128] (oldGradientScoreGradDotInputB s cur),by
    simp only [oldGradientScoreGradDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem oldGradientScoreGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input2") (inside : cur < 32) :
    Safety.traceSafeList M b oldGradientScoreGradDotLoadB s := by
  have hrun := oldGradientScoreGradDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input2"⟩ oldGradientScoreGradDotAddrBExpr) .none .zero)) := by
    rw [←oldGradientScoreGradDotAddrB_source]
    exact oldGradientScoreGradDotAddrBLayout.safe_bf16 M s b _ _ (oldGradientScoreGradDot_layout_lookup s cur h)
      (fun i=>(oldGradientScoreGradDot_layout_bound cur inside i).trans_le access)
  simp [oldGradientScoreGradDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem oldGradientScoreGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    (oldGradientScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r7_right" =
      some (oldGradientScoreGradDotInputB s cur) := by
  simp [oldGradientScoreGradDotLoadBRun,State.setReg]

theorem oldGradientScoreGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    OldGradientScoreGradDotReady (oldGradientScoreGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldGradientScoreGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldGradientScoreGradDotLoadBRun,State.setReg,h.group]

theorem oldGradientScoreGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldGradientScoreGradDotReady s cur) :
    (oldGradientScoreGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldGradientScoreGradDotLoadB_reg
#axiomsClean oldGradientScoreGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
