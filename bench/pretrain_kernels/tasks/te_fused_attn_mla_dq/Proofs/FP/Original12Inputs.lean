import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.SourceBinding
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


def queryOriginal12Head := queryOriginal12.surfaceBody.take 3
def queryOriginal12Loop :=
  match (queryOriginal12.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem queryOriginal12_split : queryOriginal12.surfaceBody=
    queryOriginal12Head ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 8) (.constNat 1) queryOriginal12Loop] := rfl

def queryOriginal12AddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def queryOriginal12AddrB (cur k j : Nat) := (((((((cur % 8) * 24576) + (j * 128) + k) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (j * 128) + k) / 24576) % 4) * 24576) + (((((cur % 8) * 24576) + (j * 128) + k) % 128) * 192) + (((((cur % 8) * 24576) + (j * 128) + k) / 128) % 192))

theorem queryOriginal12_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    queryOriginal12AddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold queryOriginal12AddrA
  omega

theorem queryOriginal12_b_bound (cur : Nat) (k : Fin 128) (j : Fin 192) :
    queryOriginal12AddrB cur k.val j.val < 196608 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold queryOriginal12AddrB
  omega

def queryOriginal12InputA (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,128] :=
  fun i=>(s.mem "vmul_1" (queryOriginal12AddrA cur i.1.val i.2.1.val)).read .bf16
def queryOriginal12InputB (s : State Carrier) (cur : Nat) : Values Carrier .bf16 [128,192] :=
  fun i=>(s.mem "input1" (queryOriginal12AddrB cur i.1.val i.2.1.val)).read .bf16

def queryOriginal12Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M queryOriginal12Head s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [queryOriginal12Head,queryOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem queryOriginal12_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b queryOriginal12Head s := by
  simp [queryOriginal12Head,queryOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem queryOriginal12_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" (queryOriginal12Prepare M s).val := by
  constructor <;> simp [queryOriginal12Prepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def queryOriginal12LoadA := queryOriginal12Loop.take 1
def queryOriginal12LoadB := (queryOriginal12Loop.drop 1).take 1
def queryOriginal12Compute := queryOriginal12Loop.drop 2

theorem queryOriginal12_parts :
    queryOriginal12Loop=queryOriginal12LoadA++queryOriginal12LoadB++queryOriginal12Compute := rfl

structure QueryOriginal12Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def queryOriginal12LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    {t : State Carrier // run M queryOriginal12LoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [queryOriginal12LoadA,queryOriginal12Loop,queryOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem queryOriginal12LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "vmul_1") :
    Safety.traceSafeList M b queryOriginal12LoadA s := by
  have axes := h.axes
  have group := h.group
  simp [queryOriginal12LoadA,queryOriginal12Loop,queryOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (queryOriginal12_a_bound cur x y).trans_le access

theorem queryOriginal12LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    (queryOriginal12LoadARun M s cur h).val.regs .bf16 [128,128] "r12_left" =
      some (queryOriginal12InputA s cur) := by
  simp [queryOriginal12LoadARun,State.setReg]
  rfl

theorem queryOriginal12LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    QueryOriginal12Ready (queryOriginal12LoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [queryOriginal12LoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [queryOriginal12LoadARun,State.setReg,h.group]

theorem queryOriginal12LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    (queryOriginal12LoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean queryOriginal12LoadA_reg
#axiomsClean queryOriginal12LoadA_safe

def queryOriginal12LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    {t : State Carrier // run M queryOriginal12LoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [queryOriginal12LoadB,queryOriginal12Loop,queryOriginal12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem queryOriginal12LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur)
    (b : RegionName→Nat) (access : 196608≤b "input1") :
    Safety.traceSafeList M b queryOriginal12LoadB s := by
  have axes := h.axes
  have group := h.group
  simp [queryOriginal12LoadB,queryOriginal12Loop,queryOriginal12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (queryOriginal12_b_bound cur x y).trans_le access

theorem queryOriginal12LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    (queryOriginal12LoadBRun M s cur h).val.regs .bf16 [128,192] "r12_right" =
      some (queryOriginal12InputB s cur) := by
  simp [queryOriginal12LoadBRun,State.setReg]
  rfl

theorem queryOriginal12LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    QueryOriginal12Ready (queryOriginal12LoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [queryOriginal12LoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [queryOriginal12LoadBRun,State.setReg,h.group]

theorem queryOriginal12LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryOriginal12Ready s cur) :
    (queryOriginal12LoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean queryOriginal12LoadB_reg
#axiomsClean queryOriginal12LoadB_safe

end
end VeriTile.Triton.FP.TEMlaPair.Forward
