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


def newQueryQueryGradDotHead := newQueryQueryGradDot.surfaceBody.take 3
def newQueryQueryGradDotLoop :=
  match (newQueryQueryGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem newQueryQueryGradDot_split : newQueryQueryGradDot.surfaceBody=
    newQueryQueryGradDotHead ++ [.forRangeDyn "r10_group" (.constNat 0) (.constNat 32) (.constNat 1) newQueryQueryGradDotLoop] := rfl

def newQueryQueryGradDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
theorem newQueryQueryGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    newQueryQueryGradDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold newQueryQueryGradDotAddrA
  omega

def newQueryQueryGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "candidate_vto_copy_3" (newQueryQueryGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def newQueryQueryGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M newQueryQueryGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newQueryQueryGradDotHead,newQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem newQueryQueryGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b newQueryQueryGradDotHead s := by
  simp [newQueryQueryGradDotHead,newQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem newQueryQueryGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r10_row" "r10_col" "r10_lane" (newQueryQueryGradDotPrepare M s).val := by
  constructor <;> simp [newQueryQueryGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def newQueryQueryGradDotLoadA := newQueryQueryGradDotLoop.take 1
def newQueryQueryGradDotLoadB := (newQueryQueryGradDotLoop.drop 1).take 1
def newQueryQueryGradDotCompute := newQueryQueryGradDotLoop.drop 2

theorem newQueryQueryGradDot_parts :
    newQueryQueryGradDotLoop=newQueryQueryGradDotLoadA++newQueryQueryGradDotLoadB++newQueryQueryGradDotCompute := rfl

structure NewQueryQueryGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r10_row" "r10_col" "r10_lane" s
  group : s.regs .nat [] "r10_group"=some (fun _=>cur)

def newQueryQueryGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M newQueryQueryGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [newQueryQueryGradDotLoadA,newQueryQueryGradDotLoop,newQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem newQueryQueryGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "candidate_vto_copy_3") :
    Safety.traceSafeList M b newQueryQueryGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [newQueryQueryGradDotLoadA,newQueryQueryGradDotLoop,newQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (newQueryQueryGradDot_a_bound cur x y).trans_le access

theorem newQueryQueryGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    (newQueryQueryGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r10_left" =
      some (newQueryQueryGradDotInputA s cur) := by
  simp [newQueryQueryGradDotLoadARun,State.setReg]
  rfl

theorem newQueryQueryGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    NewQueryQueryGradDotReady (newQueryQueryGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newQueryQueryGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newQueryQueryGradDotLoadARun,State.setReg,h.group]

theorem newQueryQueryGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    (newQueryQueryGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean newQueryQueryGradDotLoadA_reg
#axiomsClean newQueryQueryGradDotLoadA_safe

def newQueryQueryGradDotAddrBExpr : Op .nat [128,128] :=
  match newQueryQueryGradDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem newQueryQueryGradDot_loadB_code : newQueryQueryGradDotLoadB =
    [.assign .bf16 [128,128] "r10_right"
       (.alg (.load .bf16 (.region ⟨"input1"⟩ newQueryQueryGradDotAddrBExpr) .none .zero))] := rfl

def newQueryQueryGradDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% newQueryQueryGradDotAddrBExpr

theorem newQueryQueryGradDotAddrB_source :
    newQueryQueryGradDotAddrBLayout.source=newQueryQueryGradDotAddrBExpr := rfl

def newQueryQueryGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input1" (newQueryQueryGradDotAddrBLayout.values (addressRegisters "r10_group" cur) i)).read .bf16

theorem newQueryQueryGradDot_layout_lookup (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    newQueryQueryGradDotAddrBLayout.Bound s (addressRegisters "r10_group" cur) := by
  simp [newQueryQueryGradDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem newQueryQueryGradDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    newQueryQueryGradDotAddrBLayout.values (addressRegisters "r10_group" cur) i < 262144 := by
  have v := newQueryQueryGradDotAddrBLayout.bounded (addressRegisterBounds "r10_group" 32)
    (addressRegisters "r10_group" cur) (address_register_bound "r10_group" 32 cur inside) i
  have limit : (newQueryQueryGradDotAddrBLayout.bounds (addressRegisterBounds "r10_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem newQueryQueryGradDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input1"⟩ newQueryQueryGradDotAddrBExpr) .none .zero)) s =
      some (newQueryQueryGradDotInputB s cur) := by
  rw [←newQueryQueryGradDotAddrB_source]
  exact newQueryQueryGradDotAddrBLayout.load_bf16 M s _ _ (newQueryQueryGradDot_layout_lookup s cur h)

def newQueryQueryGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M newQueryQueryGradDotLoadB s=some t} := by
  have hrun := newQueryQueryGradDot_loadB_eval M s cur h
  exact ⟨s.setReg "r10_right" .bf16 [128,128] (newQueryQueryGradDotInputB s cur),by
    simp only [newQueryQueryGradDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem newQueryQueryGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input1") (inside : cur < 32) :
    Safety.traceSafeList M b newQueryQueryGradDotLoadB s := by
  have hrun := newQueryQueryGradDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input1"⟩ newQueryQueryGradDotAddrBExpr) .none .zero)) := by
    rw [←newQueryQueryGradDotAddrB_source]
    exact newQueryQueryGradDotAddrBLayout.safe_bf16 M s b _ _ (newQueryQueryGradDot_layout_lookup s cur h)
      (fun i=>(newQueryQueryGradDot_layout_bound cur inside i).trans_le access)
  simp [newQueryQueryGradDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem newQueryQueryGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    (newQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r10_right" =
      some (newQueryQueryGradDotInputB s cur) := by
  simp [newQueryQueryGradDotLoadBRun,State.setReg]

theorem newQueryQueryGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    NewQueryQueryGradDotReady (newQueryQueryGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [newQueryQueryGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [newQueryQueryGradDotLoadBRun,State.setReg,h.group]

theorem newQueryQueryGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : NewQueryQueryGradDotReady s cur) :
    (newQueryQueryGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean newQueryQueryGradDotLoadB_reg
#axiomsClean newQueryQueryGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
