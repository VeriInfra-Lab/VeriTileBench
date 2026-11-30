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


def newGradientScoreGradDotHead := newGradientScoreGradDot.surfaceBody.take 3
def newGradientScoreGradDotLoop :=
  match (newGradientScoreGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newGradientScoreGradDot_split : newGradientScoreGradDot.surfaceBody=
    newGradientScoreGradDotHead ++ [.forRangeDyn "r5_group" (.constNat 0) (.constNat 32) (.constNat 1) newGradientScoreGradDotLoop] := rfl

def newGradientScoreGradDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 2048) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
theorem newGradientScoreGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newGradientScoreGradDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newGradientScoreGradDotAddrA
  omega

def newGradientScoreGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input3" (newGradientScoreGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newGradientScoreGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newGradientScoreGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newGradientScoreGradDotHead,newGradientScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newGradientScoreGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newGradientScoreGradDotHead s := by
  simp [newGradientScoreGradDotHead,newGradientScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newGradientScoreGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r5_row" "r5_col" "r5_lane" (newGradientScoreGradDotPrepare M s).val := by
  constructor <;> simp [newGradientScoreGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newGradientScoreGradDotLoadA := newGradientScoreGradDotLoop.take 1
def newGradientScoreGradDotLoadB := (newGradientScoreGradDotLoop.drop 1).take 1
def newGradientScoreGradDotCompute := newGradientScoreGradDotLoop.drop 2

theorem newGradientScoreGradDot_parts :
    newGradientScoreGradDotLoop=newGradientScoreGradDotLoadA++newGradientScoreGradDotLoadB++newGradientScoreGradDotCompute := rfl

structure NewGradientScoreGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r5_row" "r5_col" "r5_lane" s
  group : s.regs .nat [] "r5_group"=some (fun _=>cur)

def newGradientScoreGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    {t : State Carrier // run M newGradientScoreGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newGradientScoreGradDotLoadA,newGradientScoreGradDotLoop,newGradientScoreGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newGradientScoreGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "input3") :
    Safety.traceSafeList M b newGradientScoreGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newGradientScoreGradDotLoadA,newGradientScoreGradDotLoop,newGradientScoreGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newGradientScoreGradDot_a_bound cur x y).trans_le access

theorem newGradientScoreGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    (newGradientScoreGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r5_left" =
      some (newGradientScoreGradDotInputA s cur) := by
  simp [newGradientScoreGradDotLoadARun,State.setReg]
  rfl

theorem newGradientScoreGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    NewGradientScoreGradDotReady (newGradientScoreGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newGradientScoreGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newGradientScoreGradDotLoadARun,State.setReg,h.group]

theorem newGradientScoreGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    (newGradientScoreGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newGradientScoreGradDotLoadA_reg
#axiomsClean newGradientScoreGradDotLoadA_safe

def newGradientScoreGradDotAddrBExpr : Op .nat [128,128] :=
  match newGradientScoreGradDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem newGradientScoreGradDot_loadB_code : newGradientScoreGradDotLoadB =
    [.assign .bf16 [128,128] "r5_right"
       (.alg (.load .bf16 (.region ⟨"input2"⟩ newGradientScoreGradDotAddrBExpr) .none .zero))] := rfl

def newGradientScoreGradDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% newGradientScoreGradDotAddrBExpr

theorem newGradientScoreGradDotAddrB_source :
    newGradientScoreGradDotAddrBLayout.source=newGradientScoreGradDotAddrBExpr := rfl

def newGradientScoreGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (newGradientScoreGradDotAddrBLayout.values (addressRegisters "r5_group" cur) i)).read .bf16

theorem newGradientScoreGradDot_layout_lookup (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    newGradientScoreGradDotAddrBLayout.Bound s (addressRegisters "r5_group" cur) := by
  simp [newGradientScoreGradDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem newGradientScoreGradDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    newGradientScoreGradDotAddrBLayout.values (addressRegisters "r5_group" cur) i < 262144 := by
  have v := newGradientScoreGradDotAddrBLayout.bounded (addressRegisterBounds "r5_group" 32)
    (addressRegisters "r5_group" cur) (address_register_bound "r5_group" 32 cur inside) i
  have limit : (newGradientScoreGradDotAddrBLayout.bounds (addressRegisterBounds "r5_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem newGradientScoreGradDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input2"⟩ newGradientScoreGradDotAddrBExpr) .none .zero)) s =
      some (newGradientScoreGradDotInputB s cur) := by
  rw [←newGradientScoreGradDotAddrB_source]
  exact newGradientScoreGradDotAddrBLayout.load_bf16 M s _ _ (newGradientScoreGradDot_layout_lookup s cur h)

def newGradientScoreGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    {t : State Carrier // run M newGradientScoreGradDotLoadB s=some t} := by
  have hrun := newGradientScoreGradDot_loadB_eval M s cur h
  exact ⟨s.setReg "r5_right" .bf16 [128,128] (newGradientScoreGradDotInputB s cur),by
    simp only [newGradientScoreGradDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem newGradientScoreGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input2") (inside : cur < 32) :
    Safety.traceSafeList M b newGradientScoreGradDotLoadB s := by
  have hrun := newGradientScoreGradDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input2"⟩ newGradientScoreGradDotAddrBExpr) .none .zero)) := by
    rw [←newGradientScoreGradDotAddrB_source]
    exact newGradientScoreGradDotAddrBLayout.safe_bf16 M s b _ _ (newGradientScoreGradDot_layout_lookup s cur h)
      (fun i=>(newGradientScoreGradDot_layout_bound cur inside i).trans_le access)
  simp [newGradientScoreGradDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem newGradientScoreGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    (newGradientScoreGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r5_right" =
      some (newGradientScoreGradDotInputB s cur) := by
  simp [newGradientScoreGradDotLoadBRun,State.setReg]

theorem newGradientScoreGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    NewGradientScoreGradDotReady (newGradientScoreGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newGradientScoreGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newGradientScoreGradDotLoadBRun,State.setReg,h.group]

theorem newGradientScoreGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewGradientScoreGradDotReady s cur) :
    (newGradientScoreGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newGradientScoreGradDotLoadB_reg
#axiomsClean newGradientScoreGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
