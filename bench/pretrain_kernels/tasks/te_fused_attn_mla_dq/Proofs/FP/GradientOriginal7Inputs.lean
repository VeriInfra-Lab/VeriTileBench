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


def gradientOriginal7Head := gradientOriginal7.surfaceBody.take 3
def gradientOriginal7Loop :=
  match (gradientOriginal7.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem gradientOriginal7_split : gradientOriginal7.surfaceBody=
    gradientOriginal7Head ++ [.forRangeDyn "r7_group" (.constNat 0) (.constNat 8) (.constNat 1) gradientOriginal7Loop] := rfl

def gradientOriginal7AddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 512) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def gradientOriginal7AddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (j * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (j * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (j * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (j * 128) + k) % 128))

theorem gradientOriginal7_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    gradientOriginal7AddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold gradientOriginal7AddrA
  omega

theorem gradientOriginal7_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    gradientOriginal7AddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold gradientOriginal7AddrB
  omega

def gradientOriginal7InputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input3" (gradientOriginal7AddrA cur i.1.val i.2.1.val)).read .bf16
def gradientOriginal7InputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "input2" (gradientOriginal7AddrB cur i.1.val i.2.1.val)).read .bf16

def gradientOriginal7Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M gradientOriginal7Head s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [gradientOriginal7Head,gradientOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem gradientOriginal7_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b gradientOriginal7Head s := by
  simp [gradientOriginal7Head,gradientOriginal7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem gradientOriginal7_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" (gradientOriginal7Prepare M s).val := by
  constructor <;> simp [gradientOriginal7Prepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def gradientOriginal7LoadA := gradientOriginal7Loop.take 1
def gradientOriginal7LoadB := (gradientOriginal7Loop.drop 1).take 1
def gradientOriginal7Compute := gradientOriginal7Loop.drop 2

theorem gradientOriginal7_parts :
    gradientOriginal7Loop=gradientOriginal7LoadA++gradientOriginal7LoadB++gradientOriginal7Compute := rfl

structure GradientOriginal7Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 128 128 128 "r7_row" "r7_col" "r7_lane" s
  group : s.regs .nat [] "r7_group"=some (fun _=>cur)

def gradientOriginal7LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    {t : State Carrier // run M gradientOriginal7LoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [gradientOriginal7LoadA,gradientOriginal7Loop,gradientOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem gradientOriginal7LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "input3") :
    Safety.traceSafeList M b gradientOriginal7LoadA s := by
  have axes := h.axes
  have group := h.group
  simp [gradientOriginal7LoadA,gradientOriginal7Loop,gradientOriginal7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (gradientOriginal7_a_bound cur x y).trans_le access

theorem gradientOriginal7LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    (gradientOriginal7LoadARun M s cur h).val.regs .bf16 [128,128] "r7_left" =
      some (gradientOriginal7InputA s cur) := by
  simp [gradientOriginal7LoadARun,State.setReg]
  rfl

theorem gradientOriginal7LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    GradientOriginal7Ready (gradientOriginal7LoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [gradientOriginal7LoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [gradientOriginal7LoadARun,State.setReg,h.group]

theorem gradientOriginal7LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    (gradientOriginal7LoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean gradientOriginal7LoadA_reg
#axiomsClean gradientOriginal7LoadA_safe

def gradientOriginal7LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    {t : State Carrier // run M gradientOriginal7LoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [gradientOriginal7LoadB,gradientOriginal7Loop,gradientOriginal7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem gradientOriginal7LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "input2") :
    Safety.traceSafeList M b gradientOriginal7LoadB s := by
  have axes := h.axes
  have group := h.group
  simp [gradientOriginal7LoadB,gradientOriginal7Loop,gradientOriginal7,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (gradientOriginal7_b_bound cur x y).trans_le access

theorem gradientOriginal7LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    (gradientOriginal7LoadBRun M s cur h).val.regs .bf16 [128,128] "r7_right" =
      some (gradientOriginal7InputB s cur) := by
  simp [gradientOriginal7LoadBRun,State.setReg]
  rfl

theorem gradientOriginal7LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    GradientOriginal7Ready (gradientOriginal7LoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [gradientOriginal7LoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [gradientOriginal7LoadBRun,State.setReg,h.group]

theorem gradientOriginal7LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : GradientOriginal7Ready s cur) :
    (gradientOriginal7LoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean gradientOriginal7LoadB_reg
#axiomsClean gradientOriginal7LoadB_safe

end
end VeriTile.Triton.FP.TEMlaPair.Forward
