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


def oldQueryQueryGradDotHead := oldQueryQueryGradDot.surfaceBody.take 3
def oldQueryQueryGradDotLoop :=
  match (oldQueryQueryGradDot.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem oldQueryQueryGradDot_split : oldQueryQueryGradDot.surfaceBody=
    oldQueryQueryGradDotHead ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 32) (.constNat 1) oldQueryQueryGradDotLoop] := rfl

def oldQueryQueryGradDotAddrA (cur i k : Nat) := (((((((cur % 32) * 16384) + (i * 128) + k) / 262144) % 2) * 262144) + ((((((cur % 32) * 16384) + (i * 128) + k) / 16384) % 16) * 16384) + ((((((cur % 32) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 32) * 16384) + (i * 128) + k) % 128))
theorem oldQueryQueryGradDot_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    oldQueryQueryGradDotAddrA cur i.val k.val < 524288 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold oldQueryQueryGradDotAddrA
  omega

def oldQueryQueryGradDotInputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vmul_1" (oldQueryQueryGradDotAddrA cur i.1.val i.2.1.val)).read .bf16
def oldQueryQueryGradDotPrepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M oldQueryQueryGradDotHead s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldQueryQueryGradDotHead,oldQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem oldQueryQueryGradDot_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b oldQueryQueryGradDotHead s := by
  simp [oldQueryQueryGradDotHead,oldQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem oldQueryQueryGradDot_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r12_row" "r12_col" "r12_lane" (oldQueryQueryGradDotPrepare M s).val := by
  constructor <;> simp [oldQueryQueryGradDotPrepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def oldQueryQueryGradDotLoadA := oldQueryQueryGradDotLoop.take 1
def oldQueryQueryGradDotLoadB := (oldQueryQueryGradDotLoop.drop 1).take 1
def oldQueryQueryGradDotCompute := oldQueryQueryGradDotLoop.drop 2

theorem oldQueryQueryGradDot_parts :
    oldQueryQueryGradDotLoop=oldQueryQueryGradDotLoadA++oldQueryQueryGradDotLoadB++oldQueryQueryGradDotCompute := rfl

structure OldQueryQueryGradDotReady (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def oldQueryQueryGradDotLoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M oldQueryQueryGradDotLoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [oldQueryQueryGradDotLoadA,oldQueryQueryGradDotLoop,oldQueryQueryGradDot,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem oldQueryQueryGradDotLoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 524288≤b "vmul_1") :
    Safety.traceSafeList M b oldQueryQueryGradDotLoadA s := by
  have axes := h.axes
  have group := h.group
  simp [oldQueryQueryGradDotLoadA,oldQueryQueryGradDotLoop,oldQueryQueryGradDot,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (oldQueryQueryGradDot_a_bound cur x y).trans_le access

theorem oldQueryQueryGradDotLoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    (oldQueryQueryGradDotLoadARun M s cur h).val.regs .bf16 [128,128] "r12_left" =
      some (oldQueryQueryGradDotInputA s cur) := by
  simp [oldQueryQueryGradDotLoadARun,State.setReg]
  rfl

theorem oldQueryQueryGradDotLoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    OldQueryQueryGradDotReady (oldQueryQueryGradDotLoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldQueryQueryGradDotLoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldQueryQueryGradDotLoadARun,State.setReg,h.group]

theorem oldQueryQueryGradDotLoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    (oldQueryQueryGradDotLoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldQueryQueryGradDotLoadA_reg
#axiomsClean oldQueryQueryGradDotLoadA_safe

def oldQueryQueryGradDotAddrBExpr : Op .nat [128,128] :=
  match oldQueryQueryGradDotLoadB with
  | [.assign .bf16 [128,128] _
      (.alg (.load .bf16 (.region _ address) .none .zero))] => address
  | _ => .full [128,128] (.constNat 0)

theorem oldQueryQueryGradDot_loadB_code : oldQueryQueryGradDotLoadB =
    [.assign .bf16 [128,128] "r12_right"
       (.alg (.load .bf16 (.region ⟨"input1"⟩ oldQueryQueryGradDotAddrBExpr) .none .zero))] := rfl

def oldQueryQueryGradDotAddrBLayout : NatLayout [128,128] :=
  nat_layout% oldQueryQueryGradDotAddrBExpr

theorem oldQueryQueryGradDotAddrB_source :
    oldQueryQueryGradDotAddrBLayout.source=oldQueryQueryGradDotAddrBExpr := rfl

def oldQueryQueryGradDotInputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input1" (oldQueryQueryGradDotAddrBLayout.values (addressRegisters "r12_group" cur) i)).read .bf16

theorem oldQueryQueryGradDot_layout_lookup (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    oldQueryQueryGradDotAddrBLayout.Bound s (addressRegisters "r12_group" cur) := by
  simp [oldQueryQueryGradDotAddrBLayout,NatLayout.Bound,addressRegisters,TileShape.indexToList,h.group,
    h.axes.row,h.axes.col,h.axes.lane]
  repeat' first | apply And.intro | rfl

theorem oldQueryQueryGradDot_layout_bound (cur : Nat) (inside : cur < 32) (i : TileIndex [128,128]) :
    oldQueryQueryGradDotAddrBLayout.values (addressRegisters "r12_group" cur) i < 262144 := by
  have v := oldQueryQueryGradDotAddrBLayout.bounded (addressRegisterBounds "r12_group" 32)
    (addressRegisters "r12_group" cur) (address_register_bound "r12_group" 32 cur inside) i
  have limit : (oldQueryQueryGradDotAddrBLayout.bounds (addressRegisterBounds "r12_group" 32)).hi < 262144 := by
    decide +kernel
  exact v.2.trans_lt limit

theorem oldQueryQueryGradDot_loadB_eval (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    evalExpr M (.alg (.load .bf16 (.region ⟨"input1"⟩ oldQueryQueryGradDotAddrBExpr) .none .zero)) s =
      some (oldQueryQueryGradDotInputB s cur) := by
  rw [←oldQueryQueryGradDotAddrB_source]
  exact oldQueryQueryGradDotAddrBLayout.load_bf16 M s _ _ (oldQueryQueryGradDot_layout_lookup s cur h)

def oldQueryQueryGradDotLoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    {t : State Carrier // run M oldQueryQueryGradDotLoadB s=some t} := by
  have hrun := oldQueryQueryGradDot_loadB_eval M s cur h
  exact ⟨s.setReg "r12_right" .bf16 [128,128] (oldQueryQueryGradDotInputB s cur),by
    simp only [oldQueryQueryGradDot_loadB_code,run,step,hrun,Option.bind] <;> rfl⟩

theorem oldQueryQueryGradDotLoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur)
    (b : RegionName→Nat) (access : 262144≤b "input1") (inside : cur < 32) :
    Safety.traceSafeList M b oldQueryQueryGradDotLoadB s := by
  have hrun := oldQueryQueryGradDot_loadB_eval M s cur h
  have accessSafe : Safety.safeExpr M b s
      (.alg (.load .bf16 (.region ⟨"input1"⟩ oldQueryQueryGradDotAddrBExpr) .none .zero)) := by
    rw [←oldQueryQueryGradDotAddrB_source]
    exact oldQueryQueryGradDotAddrBLayout.safe_bf16 M s b _ _ (oldQueryQueryGradDot_layout_lookup s cur h)
      (fun i=>(oldQueryQueryGradDot_layout_bound cur inside i).trans_le access)
  simp [oldQueryQueryGradDot_loadB_code,Safety.traceSafeList,Safety.stepSafe,run,step,hrun,accessSafe]

theorem oldQueryQueryGradDotLoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    (oldQueryQueryGradDotLoadBRun M s cur h).val.regs .bf16 [128,128] "r12_right" =
      some (oldQueryQueryGradDotInputB s cur) := by
  simp [oldQueryQueryGradDotLoadBRun,State.setReg]

theorem oldQueryQueryGradDotLoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    OldQueryQueryGradDotReady (oldQueryQueryGradDotLoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [oldQueryQueryGradDotLoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [oldQueryQueryGradDotLoadBRun,State.setReg,h.group]

theorem oldQueryQueryGradDotLoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : OldQueryQueryGradDotReady s cur) :
    (oldQueryQueryGradDotLoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean oldQueryQueryGradDotLoadB_reg
#axiomsClean oldQueryQueryGradDotLoadB_safe

end
end VeriTile.Triton.FP.BaddbmmMask
