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


def newForwardEndDotHead := newForwardEndDot.surfaceBody.take 3
def newForwardEndDotLoop :=
  match (newForwardEndDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newForwardEndDot_split : newForwardEndDot.surfaceBody=
    newForwardEndDotHead ++ [.forRangeDyn "r6_group" (.constNat 0) (.constNat 32) (.constNat 1) newForwardEndDotLoop] := rfl

def newForwardEndDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
def newForwardEndDotAddrB (cur k j : Nat) := (((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 131072) + ((((((((((cur % 32) * 16384) + (k * 128) + j) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (k * 128) + j) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128)) / 32768) % 8) * 16384) + ((((((cur % 32) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (k * 128) + j) % 128))

theorem newForwardEndDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newForwardEndDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newForwardEndDotAddrA
  omega

theorem newForwardEndDot_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    newForwardEndDotAddrB cur k.val j.val < 262144 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold newForwardEndDotAddrB
  omega

def newForwardEndDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_1" (newForwardEndDotAddrA cur i.1.val i.2.1.val)).read .bf16

def newForwardEndDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newForwardEndDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newForwardEndDotHead,newForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newForwardEndDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newForwardEndDotHead s := by
  simp [newForwardEndDotHead,newForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newForwardEndDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r6_row" "r6_col" "r6_lane" (newForwardEndDotPrepare M s).val := by
  constructor <;> simp [newForwardEndDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newForwardEndDotLoadA := newForwardEndDotLoop.take 1
def newForwardEndDotLoadB := (newForwardEndDotLoop.drop 1).take 1
def newForwardEndDotCompute := newForwardEndDotLoop.drop 2

theorem newForwardEndDot_parts :
    newForwardEndDotLoop=newForwardEndDotLoadA++newForwardEndDotLoadB++newForwardEndDotCompute := rfl

structure NewForwardEndDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r6_row" "r6_col" "r6_lane" s
  group : s.regs .nat [] "r6_group"=some (fun _=>cur)

def newForwardEndDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    {t : State Carrier // run M newForwardEndDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newForwardEndDotLoadA,newForwardEndDotLoop,newForwardEndDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newForwardEndDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b newForwardEndDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newForwardEndDotLoadA,newForwardEndDotLoop,newForwardEndDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newForwardEndDot_a_bound cur x y).trans_le access

theorem newForwardEndDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    (newForwardEndDotLoadARun M s cur h).val.regs .bf16 [128,128] "r6_left" =
      some (newForwardEndDotInputA s cur) := by
  simp [newForwardEndDotLoadARun,State.setReg]
  rfl

theorem newForwardEndDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    NewForwardEndDotReady (newForwardEndDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newForwardEndDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newForwardEndDotLoadARun,State.setReg,h.group]

theorem newForwardEndDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    (newForwardEndDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newForwardEndDotLoadA_reg
#axiomsClean newForwardEndDotLoadA_safe

def newForwardEndDotAddrBExpr : Op .nat [128,128] :=
  match newForwardEndDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem newForwardEndDot_loadB_code : newForwardEndDotLoadB =
    [.assign .bf16 [128,128] "r6_right"
       (.alg (.load .bf16 (.region ⟨"input2"⟩ newForwardEndDotAddrBExpr) .none .zero))] := rfl

def newForwardEndDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% newForwardEndDotAddrBExpr

theorem newForwardEndDotAddrB_source :
    newForwardEndDotAddrBLayout.source=newForwardEndDotAddrBExpr := rfl

def newForwardEndDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (newForwardEndDotAddrBLayout.values (addressRegisters "r6_group" cur) i)).read .bf16

theorem newForwardEndDot_layout_lookup (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    newForwardEndDotAddrBLayout.Bound s (addressRegisters "r6_group" cur) := by
  simp [newForwardEndDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem newForwardEndDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    newForwardEndDotAddrBLayout.values (addressRegisters "r6_group" cur) i < 262144 := by
  have v := newForwardEndDotAddrBLayout.bounded (addressRegisterBounds "r6_group" 32)
    (addressRegisters "r6_group" cur) (address_register_bound "r6_group" 32 cur inside) i
  have limit : (newForwardEndDotAddrBLayout.bounds (addressRegisterBounds "r6_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem newForwardEndDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input2"⟩ newForwardEndDotAddrBExpr) .none .zero)) s =
      some (newForwardEndDotInputB s cur) := by
  rw [←newForwardEndDotAddrB_source]
  exact newForwardEndDotAddrBLayout.load_bf16 M s _ _ (newForwardEndDot_layout_lookup s cur h)

def newForwardEndDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    {t : State Carrier // run M newForwardEndDotLoadB s=some t} := by
  have hrun := newForwardEndDot_loadB_eval M s cur h
  exact ⟨s.setReg "r6_right" .bf16 [128,128] (newForwardEndDotInputB s cur),by
    simp only [newForwardEndDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem newForwardEndDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input2") (inside : cur < 32) :
    Safety.traceSafeList M b newForwardEndDotLoadB s := by
  have hrun := newForwardEndDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input2"⟩ newForwardEndDotAddrBExpr) .none .zero)) := by
    rw [←newForwardEndDotAddrB_source]
    exact newForwardEndDotAddrBLayout.safe_bf16 M s b _ _ (newForwardEndDot_layout_lookup s cur h)
      (fun i=>(newForwardEndDot_layout_bound cur inside i).trans_le access)
  simp [newForwardEndDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem newForwardEndDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    (newForwardEndDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r6_right" =
      some (newForwardEndDotInputB s cur) := by
  simp [newForwardEndDotLoadBRun,State.setReg]

theorem newForwardEndDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    NewForwardEndDotReady (newForwardEndDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newForwardEndDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newForwardEndDotLoadBRun,State.setReg,h.group]

theorem newForwardEndDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewForwardEndDotReady s cur) :
    (newForwardEndDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newForwardEndDotLoadB_reg
#axiomsClean newForwardEndDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
