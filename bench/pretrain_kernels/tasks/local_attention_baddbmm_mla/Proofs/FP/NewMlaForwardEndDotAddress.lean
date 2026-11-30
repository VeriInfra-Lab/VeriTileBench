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


def newMlaForwardEndDotHead := newMlaForwardEndDot.surfaceBody.take 3
def newMlaForwardEndDotLoop :=
  match (newMlaForwardEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newMlaForwardEndDot_split : newMlaForwardEndDot.surfaceBody=
    newMlaForwardEndDotHead ++ [.forRangeDyn "r6_group" (.constNat 0) (.constNat 8) (.constNat 1) newMlaForwardEndDotLoop] := rfl

def newMlaForwardEndDotAddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def newMlaForwardEndDotAddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem newMlaForwardEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newMlaForwardEndDotAddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newMlaForwardEndDotAddrA
  omega

theorem newMlaForwardEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newMlaForwardEndDotAddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newMlaForwardEndDotAddrB
  omega

def newMlaForwardEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_1" (newMlaForwardEndDotAddrA cur i.1.val i.2.1.val)).read .bf16

def newMlaForwardEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newMlaForwardEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newMlaForwardEndDotHead,newMlaForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newMlaForwardEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newMlaForwardEndDotHead s := by
  simp [newMlaForwardEndDotHead,newMlaForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newMlaForwardEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r6_row" "r6_col" "r6_lane" (newMlaForwardEndDotPrepare M s).val := by
  constructor <;> simp [newMlaForwardEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newMlaForwardEndDotLoadA := newMlaForwardEndDotLoop.take 1
def newMlaForwardEndDotLoadB := (newMlaForwardEndDotLoop.drop 1).take 1
def newMlaForwardEndDotCompute := newMlaForwardEndDotLoop.drop 2

theorem newMlaForwardEndDot_parts :
    newMlaForwardEndDotLoop=newMlaForwardEndDotLoadA++newMlaForwardEndDotLoadB++newMlaForwardEndDotCompute := rfl

structure NewMlaForwardEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s
  group : s.regs .nat [] "r6_group"=some (fun _=>cur)

def newMlaForwardEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    {t : State Carrier // run M newMlaForwardEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newMlaForwardEndDotLoadA,newMlaForwardEndDotLoop,newMlaForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newMlaForwardEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b newMlaForwardEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newMlaForwardEndDotLoadA,newMlaForwardEndDotLoop,newMlaForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newMlaForwardEndDot_a_bound cur x y).trans_le access

theorem newMlaForwardEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    (newMlaForwardEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r6_left" =
      some (newMlaForwardEndDotInputA s cur) := by
  simp [newMlaForwardEndDotLoadARun,State.setReg]
  rfl

theorem newMlaForwardEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    NewMlaForwardEndDotReady (newMlaForwardEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaForwardEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaForwardEndDotLoadARun,State.setReg,h.group]

theorem newMlaForwardEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    (newMlaForwardEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaForwardEndDotLoadA_reg
#axiomsClean newMlaForwardEndDotLoadA_safe

def newMlaForwardEndDotAddrBExpr : Op .nat [128,128] :=
  match newMlaForwardEndDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem newMlaForwardEndDot_loadB_code : newMlaForwardEndDotLoadB =
    [.assign .bf16 [128,128] "r6_right"
       (.alg (.load .bf16 (.region ⟨"input2"⟩ newMlaForwardEndDotAddrBExpr) .none .zero))] := rfl

def newMlaForwardEndDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% newMlaForwardEndDotAddrBExpr

theorem newMlaForwardEndDotAddrB_source :
    newMlaForwardEndDotAddrBLayout.source=newMlaForwardEndDotAddrBExpr := rfl

def newMlaForwardEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (newMlaForwardEndDotAddrBLayout.values (addressRegisters "r6_group" cur) i)).read .bf16

theorem newMlaForwardEndDot_layout_lookup (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    newMlaForwardEndDotAddrBLayout.Bound s (addressRegisters "r6_group" cur) := by
  simp [newMlaForwardEndDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem newMlaForwardEndDot_layout_bound (cur : Nat) (inside : cur < 8) (i : TileIndex [128,128]) :
    newMlaForwardEndDotAddrBLayout.values (addressRegisters "r6_group" cur) i < 131072 := by
  have v := newMlaForwardEndDotAddrBLayout.bounded (addressRegisterBounds "r6_group" 8)
    (addressRegisters "r6_group" cur) (address_register_bound "r6_group" 8 cur inside) i
  have limit : (newMlaForwardEndDotAddrBLayout.bounds (addressRegisterBounds "r6_group" 8)).hi < 131072 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem newMlaForwardEndDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input2"⟩ newMlaForwardEndDotAddrBExpr) .none .zero)) s =
      some (newMlaForwardEndDotInputB s cur) := by
  rw [←newMlaForwardEndDotAddrB_source]
  exact newMlaForwardEndDotAddrBLayout.load_bf16 M s _ _ (newMlaForwardEndDot_layout_lookup s cur h)

def newMlaForwardEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    {t : State Carrier // run M newMlaForwardEndDotLoadB s=some t} := by
  have hrun := newMlaForwardEndDot_loadB_eval M s cur h
  exact ⟨s.setReg "r6_right" .bf16 [128,128] (newMlaForwardEndDotInputB s cur),by
    simp only [newMlaForwardEndDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem newMlaForwardEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") (inside : cur < 8) :
    Safety.traceSafeList M b newMlaForwardEndDotLoadB s := by
  have hrun := newMlaForwardEndDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input2"⟩ newMlaForwardEndDotAddrBExpr) .none .zero)) := by
    rw [←newMlaForwardEndDotAddrB_source]
    exact newMlaForwardEndDotAddrBLayout.safe_bf16 M s b _ _ (newMlaForwardEndDot_layout_lookup s cur h)
      (fun i=>(newMlaForwardEndDot_layout_bound cur inside i).trans_le access)
  simp [newMlaForwardEndDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem newMlaForwardEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    (newMlaForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_right" =
      some (newMlaForwardEndDotInputB s cur) := by
  simp [newMlaForwardEndDotLoadBRun,State.setReg]

theorem newMlaForwardEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    NewMlaForwardEndDotReady (newMlaForwardEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newMlaForwardEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newMlaForwardEndDotLoadBRun,State.setReg,h.group]

theorem newMlaForwardEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewMlaForwardEndDotReady s cur) :
    (newMlaForwardEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newMlaForwardEndDotLoadB_reg
#axiomsClean newMlaForwardEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
