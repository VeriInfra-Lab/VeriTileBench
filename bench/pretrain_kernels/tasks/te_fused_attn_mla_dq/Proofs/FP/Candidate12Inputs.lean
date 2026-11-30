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


def queryCandidate12Head := queryCandidate12.surfaceBody.take 3
def queryCandidate12Loop :=
  match (queryCandidate12.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ body) => body
  | _ => []

theorem queryCandidate12_split : queryCandidate12.surfaceBody=
    queryCandidate12Head ++ [.forRangeDyn "r12_group" (.constNat 0) (.constNat 8) (.constNat 1) queryCandidate12Loop] := rfl

def queryCandidate12AddrA (cur i k : Nat) := (((((((cur % 8) * 16384) + (i * 128) + k) / 65536) % 2) * 65536) + ((((((cur % 8) * 16384) + (i * 128) + k) / 16384) % 4) * 16384) + ((((((cur % 8) * 16384) + (i * 128) + k) / 128) % 128) * 128) + ((((cur % 8) * 16384) + (i * 128) + k) % 128))
def queryCandidate12AddrB (cur k j : Nat) := (((((((cur % 8) * 24576) + (j * 128) + k) / 98304) % 2) * 98304) + ((((((cur % 8) * 24576) + (j * 128) + k) / 24576) % 4) * 24576) + (((((cur % 8) * 24576) + (j * 128) + k) % 128) * 192) + (((((cur % 8) * 24576) + (j * 128) + k) / 128) % 192))

theorem queryCandidate12_a_bound (cur : Nat) (i : Fin 128) (k : Fin 128) :
    queryCandidate12AddrA cur i.val k.val < 131072 := by
  have hi := i.isLt
  have hk := k.isLt
  unfold queryCandidate12AddrA
  omega

theorem queryCandidate12_b_bound (cur : Nat) (k : Fin 128) (j : Fin 192) :
    queryCandidate12AddrB cur k.val j.val < 196608 := by
  have hk := k.isLt
  have hj := j.isLt
  unfold queryCandidate12AddrB
  omega

def queryCandidate12InputA (M : Algebra Carrier) (s : State Carrier) (cur : Nat) : Values Carrier .real [128,128] :=
  fun i=>M.fp32Load ((s.mem "candidate_vmul_1" (queryCandidate12AddrA cur i.1.val i.2.1.val)).read .real)
def queryCandidate12InputB (M : Algebra Carrier) (s : State Carrier) (cur : Nat) : Values Carrier .real [128,192] :=
  fun i=>M.fp32Load ((s.mem "candidate_vto_copy_1" (queryCandidate12AddrB cur i.1.val i.2.1.val)).read .real)

def queryCandidate12Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M queryCandidate12Head s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [queryCandidate12Head,queryCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]
  rfl

theorem queryCandidate12_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) :
    Safety.traceSafeList M b queryCandidate12Head s := by
  simp [queryCandidate12Head,queryCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex]

theorem queryCandidate12_axes (M : Algebra Carrier) (s : State Carrier) :
    TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" (queryCandidate12Prepare M s).val := by
  constructor <;> simp [queryCandidate12Prepare,State.setReg]

/-- Each indexed operand is loaded before the dot register is evaluated. -/
def queryCandidate12LoadA := queryCandidate12Loop.take 1
def queryCandidate12LoadB := (queryCandidate12Loop.drop 1).take 1
def queryCandidate12Compute := queryCandidate12Loop.drop 2

theorem queryCandidate12_parts :
    queryCandidate12Loop=queryCandidate12LoadA++queryCandidate12LoadB++queryCandidate12Compute := rfl

structure QueryCandidate12Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : TiledDot.Axes 128 192 128 "r12_row" "r12_col" "r12_lane" s
  group : s.regs .nat [] "r12_group"=some (fun _=>cur)

def queryCandidate12LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    {t : State Carrier // run M queryCandidate12LoadA s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [queryCandidate12LoadA,queryCandidate12Loop,queryCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem queryCandidate12LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur)
    (b : RegionName→Nat) (access : 131072≤b "candidate_vmul_1") :
    Safety.traceSafeList M b queryCandidate12LoadA s := by
  have axes := h.axes
  have group := h.group
  simp [queryCandidate12LoadA,queryCandidate12Loop,queryCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (queryCandidate12_a_bound cur x y).trans_le access

theorem queryCandidate12LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    (queryCandidate12LoadARun M s cur h).val.regs .real [128,128] "r12_left" =
      some (queryCandidate12InputA M s cur) := by
  simp [queryCandidate12LoadARun,State.setReg]
  rfl

theorem queryCandidate12LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    QueryCandidate12Ready (queryCandidate12LoadARun M s cur h).val cur := by
  constructor
  · constructor <;> simp [queryCandidate12LoadARun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [queryCandidate12LoadARun,State.setReg,h.group]

theorem queryCandidate12LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    (queryCandidate12LoadARun M s cur h).val.mem=s.mem := rfl

#axiomsClean queryCandidate12LoadA_reg
#axiomsClean queryCandidate12LoadA_safe

def queryCandidate12LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    {t : State Carrier // run M queryCandidate12LoadB s=some t} := by
  have axes := h.axes
  have group := h.group
  refine ⟨?_,?_⟩
  swap
  simp [queryCandidate12LoadB,queryCandidate12Loop,queryCandidate12,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  rfl

theorem queryCandidate12LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur)
    (b : RegionName→Nat) (access : 196608≤b "candidate_vto_copy_1") :
    Safety.traceSafeList M b queryCandidate12LoadB s := by
  have axes := h.axes
  have group := h.group
  simp [queryCandidate12LoadB,queryCandidate12Loop,queryCandidate12,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv,
    TileShape.dropInsertedIndex,axes.row,axes.col,axes.lane,group]
  intro x y
  exact (queryCandidate12_b_bound cur x y).trans_le access

theorem queryCandidate12LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    (queryCandidate12LoadBRun M s cur h).val.regs .real [128,192] "r12_right" =
      some (queryCandidate12InputB M s cur) := by
  simp [queryCandidate12LoadBRun,State.setReg]
  rfl

theorem queryCandidate12LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    QueryCandidate12Ready (queryCandidate12LoadBRun M s cur h).val cur := by
  constructor
  · constructor <;> simp [queryCandidate12LoadBRun,State.setReg,h.axes.row,h.axes.col,h.axes.lane]
  · simp [queryCandidate12LoadBRun,State.setReg,h.group]

theorem queryCandidate12LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (h : QueryCandidate12Ready s cur) :
    (queryCandidate12LoadBRun M s cur h).val.mem=s.mem := rfl

#axiomsClean queryCandidate12LoadB_reg
#axiomsClean queryCandidate12LoadB_safe

end
end VeriTile.Triton.FP.TEMlaPair.Forward
