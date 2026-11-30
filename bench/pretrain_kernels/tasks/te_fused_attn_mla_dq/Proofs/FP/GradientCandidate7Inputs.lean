import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCore
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


def gradientCandidate7Head := gradientCandidate7.surfaceBody.take 3
def gradientCandidate7Loop :=
  match (gradientCandidate7.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem gradientCandidate7_split : gradientCandidate7.surfaceBody=
    gradientCandidate7Head ++ [.forRangeDyn "r7_group" (.constNat 0) (.constNat 8) (.constNat 1) gradientCandidate7Loop] := rfl

def gradientCandidate7AddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 512) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def gradientCandidate7AddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (j * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (j * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (j * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (j * 128) + k) % 128))

theorem gradientCandidate7_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    gradientCandidate7AddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold gradientCandidate7AddrA
  omega

theorem gradientCandidate7_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    gradientCandidate7AddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold gradientCandidate7AddrB
  omega

def gradientCandidate7InputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input3" (gradientCandidate7AddrA cur i.1.val i.2.1.val)).read .bf16
def gradientCandidate7InputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (gradientCandidate7AddrB cur i.1.val i.2.1.val)).read .bf16

def gradientCandidate7Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M gradientCandidate7Head s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientCandidate7Head,gradientCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem gradientCandidate7_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b gradientCandidate7Head s := by
  simp [gradientCandidate7Head,gradientCandidate7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem gradientCandidate7_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" (gradientCandidate7Prepare M s).val := by
  constructor <;> simp [gradientCandidate7Prepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def gradientCandidate7LoadA := gradientCandidate7Loop.take 1
def gradientCandidate7LoadB := (gradientCandidate7Loop.drop 1).take 1
def gradientCandidate7Compute := gradientCandidate7Loop.drop 2

theorem gradientCandidate7_parts :
    gradientCandidate7Loop=gradientCandidate7LoadA++gradientCandidate7LoadB++gradientCandidate7Compute := rfl

structure GradientCandidate7Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" s
  group : s.regs .nat [] "r7_group"=some (fun _=>cur)

def gradientCandidate7LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    {t : State Carrier // run M gradientCandidate7LoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [gradientCandidate7LoadA,gradientCandidate7Loop,gradientCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem gradientCandidate7LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "input3") :
    Safety.traceSafeList M b gradientCandidate7LoadA s := by
  have axes := h.axes
  have group := h.group
  simp [gradientCandidate7LoadA,gradientCandidate7Loop,gradientCandidate7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (gradientCandidate7_a_bound cur x y).trans_le access

theorem gradientCandidate7LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    (gradientCandidate7LoadARun M s cur h).val.regs .bf16 [128,128] "r7_left" =
      some (gradientCandidate7InputA s cur) := by
  simp [gradientCandidate7LoadARun,State.setReg]
  rfl

theorem gradientCandidate7LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    GradientCandidate7Ready (gradientCandidate7LoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [gradientCandidate7LoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [gradientCandidate7LoadARun,State.setReg,h.group]

theorem gradientCandidate7LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    (gradientCandidate7LoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean gradientCandidate7LoadA_reg
#axiomsClean gradientCandidate7LoadA_safe

def gradientCandidate7LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    {t : State Carrier // run M gradientCandidate7LoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [gradientCandidate7LoadB,gradientCandidate7Loop,gradientCandidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem gradientCandidate7LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") :
    Safety.traceSafeList M b gradientCandidate7LoadB s := by
  have axes := h.axes
  have group := h.group
  simp [gradientCandidate7LoadB,gradientCandidate7Loop,gradientCandidate7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (gradientCandidate7_b_bound cur x y).trans_le access

theorem gradientCandidate7LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    (gradientCandidate7LoadBRun M s cur h).val.regs .bf16 [128,128] "r7_right" =
      some (gradientCandidate7InputB s cur) := by
  simp [gradientCandidate7LoadBRun,State.setReg]
  rfl

theorem gradientCandidate7LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    GradientCandidate7Ready (gradientCandidate7LoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [gradientCandidate7LoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [gradientCandidate7LoadBRun,State.setReg,h.group]

theorem gradientCandidate7LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientCandidate7Ready s cur) :
    (gradientCandidate7LoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean gradientCandidate7LoadB_reg
#axiomsClean gradientCandidate7LoadB_safe

end
end VeriTile.Triton.FP.TEMlaPair.Forward
