import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.SourceBinding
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


def keyOriginal12Head := keyOriginal12.surfaceBody.take 3
def keyOriginal12Loop :=
  match (keyOriginal12.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem keyOriginal12_split : keyOriginal12.surfaceBody=
    keyOriginal12Head ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 8) (.constNat 1) keyOriginal12Loop] := rfl

def keyOriginal12AddrA (cur i k : Nat) := (((((((cur % 8) * 24576) + (k * 192) + i) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (k * 192) + i) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (k * 192) + i) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (k * 192) + i) % 192))
def keyOriginal12AddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem keyOriginal12_a_bound (cur : Nat) (i : Fin 192) (k : Fin 128) :
    keyOriginal12AddrA cur i.val k.val < 196608 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold keyOriginal12AddrA
  omega

theorem keyOriginal12_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    keyOriginal12AddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold keyOriginal12AddrB
  omega

def keyOriginal12InputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [192,128] :=
  fun i=>(s.mem "input0" (keyOriginal12AddrA cur i.1.val i.2.1.val)).read .bf16
def keyOriginal12InputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vmul_1" (keyOriginal12AddrB cur i.1.val i.2.1.val)).read .bf16

def keyOriginal12Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M keyOriginal12Head s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [keyOriginal12Head,keyOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem keyOriginal12_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b keyOriginal12Head s := by
  simp [keyOriginal12Head,keyOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem keyOriginal12_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" (keyOriginal12Prepare M s).val := by
  constructor <;> simp [keyOriginal12Prepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def keyOriginal12LoadA := keyOriginal12Loop.take 1
def keyOriginal12LoadB := (keyOriginal12Loop.drop 1).take 1
def keyOriginal12Compute := keyOriginal12Loop.drop 2

theorem keyOriginal12_parts :
    keyOriginal12Loop=keyOriginal12LoadA++keyOriginal12LoadB++keyOriginal12Compute := rfl

structure KeyOriginal12Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def keyOriginal12LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    {t : State Carrier // run M keyOriginal12LoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [keyOriginal12LoadA,keyOriginal12Loop,keyOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem keyOriginal12LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur)
    (b : RegionName→Nat) (access : 196608≤b "input0") :
    Safety.traceSafeList M b keyOriginal12LoadA s := by
  have axes := h.axes
  have group := h.group
  simp [keyOriginal12LoadA,keyOriginal12Loop,keyOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (keyOriginal12_a_bound cur x y).trans_le access

theorem keyOriginal12LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    (keyOriginal12LoadARun M s cur h).val.regs .bf16 [192,128] "r12_left" =
      some (keyOriginal12InputA s cur) := by
  simp [keyOriginal12LoadARun,State.setReg]
  rfl

theorem keyOriginal12LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    KeyOriginal12Ready (keyOriginal12LoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [keyOriginal12LoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [keyOriginal12LoadARun,State.setReg,h.group]

theorem keyOriginal12LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    (keyOriginal12LoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean keyOriginal12LoadA_reg
#axiomsClean keyOriginal12LoadA_safe

def keyOriginal12LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    {t : State Carrier // run M keyOriginal12LoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [keyOriginal12LoadB,keyOriginal12Loop,keyOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem keyOriginal12LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "vmul_1") :
    Safety.traceSafeList M b keyOriginal12LoadB s := by
  have axes := h.axes
  have group := h.group
  simp [keyOriginal12LoadB,keyOriginal12Loop,keyOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (keyOriginal12_b_bound cur x y).trans_le access

theorem keyOriginal12LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    (keyOriginal12LoadBRun M s cur h).val.regs .bf16 [128,128] "r12_right" =
      some (keyOriginal12InputB s cur) := by
  simp [keyOriginal12LoadBRun,State.setReg]
  rfl

theorem keyOriginal12LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    KeyOriginal12Ready (keyOriginal12LoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [keyOriginal12LoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [keyOriginal12LoadBRun,State.setReg,h.group]

theorem keyOriginal12LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyOriginal12Ready s cur) :
    (keyOriginal12LoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean keyOriginal12LoadB_reg
#axiomsClean keyOriginal12LoadB_safe

end
end VeriTile.Triton.FP.TEMlaPair.Forward
