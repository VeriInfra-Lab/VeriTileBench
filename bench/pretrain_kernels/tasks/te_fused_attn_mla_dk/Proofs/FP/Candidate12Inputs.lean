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


def keyCandidate12Head := keyCandidate12.surfaceBody.take 3
def keyCandidate12Loop :=
  match (keyCandidate12.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem keyCandidate12_split : keyCandidate12.surfaceBody=
    keyCandidate12Head ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 8) (.constNat 1) keyCandidate12Loop] := rfl

def keyCandidate12AddrA (cur i k : Nat) := (((((((cur % 8) * 24576) + (k * 192) + i) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (k * 192) + i) / 24576) % 4) * 24576) + ((((((cur % 8) * 24576) + (k * 192) + i) / 192) % 128) * 192) + ((((cur % 8) * 24576) + (k * 192) + i) % 192))
def keyCandidate12AddrB (cur k j : Nat) := (((((((cur % 8) * 16384) + (k * 128) + j) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (k * 128) + j) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (k * 128) + j) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (k * 128) + j) % 128))

theorem keyCandidate12_a_bound (cur : Nat) (i : Fin 192) (k : Fin 128) :
    keyCandidate12AddrA cur i.val k.val < 196608 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold keyCandidate12AddrA
  omega

theorem keyCandidate12_b_bound (cur : Nat) (k : Fin 128) (j : Fin 128) :
    keyCandidate12AddrB cur k.val j.val < 131072 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold keyCandidate12AddrB
  omega

def keyCandidate12InputA (M : Algebra Carrier) (s : State Carrier) (cur : Nat) : Values Carrier .real [192,128] :=
  fun i=>M.fp32Load ((s.mem "candidate_vto_copy" (keyCandidate12AddrA cur i.1.val i.2.1.val)).read .real)
def keyCandidate12InputB (M : Algebra Carrier) (s : State Carrier) (cur : Nat) : Values Carrier .real [128,128] :=
  fun i=>M.fp32Load ((s.mem "candidate_vmul_1" (keyCandidate12AddrB cur i.1.val i.2.1.val)).read .real)

def keyCandidate12Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M keyCandidate12Head s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [keyCandidate12Head,keyCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem keyCandidate12_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b keyCandidate12Head s := by
  simp [keyCandidate12Head,keyCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem keyCandidate12_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" (keyCandidate12Prepare M s).val := by
  constructor <;> simp [keyCandidate12Prepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def keyCandidate12LoadA := keyCandidate12Loop.take 1
def keyCandidate12LoadB := (keyCandidate12Loop.drop 1).take 1
def keyCandidate12Compute := keyCandidate12Loop.drop 2

theorem keyCandidate12_parts :
    keyCandidate12Loop=keyCandidate12LoadA++keyCandidate12LoadB++keyCandidate12Compute := rfl

structure KeyCandidate12Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 192 128 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def keyCandidate12LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    {t : State Carrier // run M keyCandidate12LoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [keyCandidate12LoadA,keyCandidate12Loop,keyCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem keyCandidate12LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur)
    (b : RegionName→Nat) (access : 196608≤b "candidate_vto_copy") :
    Safety.traceSafeList M b keyCandidate12LoadA s := by
  have axes := h.axes
  have group := h.group
  simp [keyCandidate12LoadA,keyCandidate12Loop,keyCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (keyCandidate12_a_bound cur x y).trans_le access

theorem keyCandidate12LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    (keyCandidate12LoadARun M s cur h).val.regs .real [192,128] "r12_left" =
      some (keyCandidate12InputA M s cur) := by
  simp [keyCandidate12LoadARun,State.setReg]
  rfl

theorem keyCandidate12LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    KeyCandidate12Ready (keyCandidate12LoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [keyCandidate12LoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [keyCandidate12LoadARun,State.setReg,h.group]

theorem keyCandidate12LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    (keyCandidate12LoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean keyCandidate12LoadA_reg
#axiomsClean keyCandidate12LoadA_safe

def keyCandidate12LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    {t : State Carrier // run M keyCandidate12LoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [keyCandidate12LoadB,keyCandidate12Loop,keyCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem keyCandidate12LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "candidate_vmul_1") :
    Safety.traceSafeList M b keyCandidate12LoadB s := by
  have axes := h.axes
  have group := h.group
  simp [keyCandidate12LoadB,keyCandidate12Loop,keyCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (keyCandidate12_b_bound cur x y).trans_le access

theorem keyCandidate12LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    (keyCandidate12LoadBRun M s cur h).val.regs .real [128,128] "r12_right" =
      some (keyCandidate12InputB M s cur) := by
  simp [keyCandidate12LoadBRun,State.setReg]
  rfl

theorem keyCandidate12LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    KeyCandidate12Ready (keyCandidate12LoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [keyCandidate12LoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [keyCandidate12LoadBRun,State.setReg,h.group]

theorem keyCandidate12LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : KeyCandidate12Ready s cur) :
    (keyCandidate12LoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean keyCandidate12LoadB_reg
#axiomsClean keyCandidate12LoadB_safe

end
end VeriTile.Triton.FP.TEMlaPair.Forward
