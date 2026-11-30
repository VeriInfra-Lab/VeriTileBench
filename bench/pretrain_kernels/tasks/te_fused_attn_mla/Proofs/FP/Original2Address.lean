import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.BatchLoadLayout

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def original2Head := original2.surfaceBody.take 3

def original2Loop : List ComputeStmt :=
  match original2.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def original2LoadA := original2Loop.take 1
def original2LoadB := (original2Loop.drop 1).take 1
def original2Compute := original2Loop.drop 2

theorem original2_split :
    original2.surfaceBody = original2Head ++
      [.forRangeDyn "r2_group" (.constNat 0) (.constNat 8) (.constNat 1) original2Loop] := rfl

theorem original2_parts :
    original2Loop = original2LoadA ++ (original2LoadB ++ original2Compute) := rfl

structure Original2Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 192 "r2_row" "r2_col" "r2_lane" s
  group : s.regs .nat [] "r2_group" = some (fun _ => cur)

private def original2IndexState (s : State Carrier) : State Carrier :=
  ((s.setReg "r2_row" .nat [128] (fun i => i.1.val)).setReg
     "r2_col" .nat [128] (fun i => i.1.val)).setReg
     "r2_lane" .nat [192] (fun i => i.1.val)

def original2Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M original2Head s = some t} := by
  refine ⟨original2IndexState s, ?_⟩
  simp [original2Head,original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,original2IndexState]

theorem original2_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 192 "r2_row" "r2_col" "r2_lane" (original2Prepare M s).val := by
  constructor <;> simp [original2Prepare,original2IndexState,State.setReg]

theorem original2_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName → Nat) :
    Safety.traceSafeList M b original2Head s := by
  simp [original2Head,original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def]

def original2AddrA (g i j : Nat) : Nat := g % 8 * 24576 + i * 192 + j

def original2InputA (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,192] :=
  fun i => (s.mem "input0" (original2AddrA cur i.1.val i.2.1.val)).read .bf16

def original2LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    {t : State Carrier // run M original2LoadA s = some t} := by
  refine ⟨s.setReg "r2_left" .bf16 [128,192] (original2InputA s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 192) := leftLayout192 cur i j
  simp [original2LoadA,original2Loop,original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    original2InputA,original2AddrA,addresses]
  try rfl

theorem original2LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    Original2Ready (original2LoadARun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [original2LoadARun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [original2LoadARun,State.setReg,ready.group]

theorem original2LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    (original2LoadARun M s cur ready).val.mem = s.mem := rfl

theorem original2LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    (original2LoadARun M s cur ready).val.regs .bf16 [128,192] "r2_left" = some (original2InputA s cur) := by
  simp [original2LoadARun,State.setReg]

theorem original2LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur)
    (b : RegionName → Nat) (input : 196608 ≤ b "input0") :
    Safety.traceSafeList M b original2LoadA s := by
  have addresses (i : Fin 128) (j : Fin 192) := leftLayout192 cur i j
  simp [original2LoadA,original2Loop,original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,addresses]
  intro i j
  have hg : cur % 8 < 8 := Nat.mod_lt cur (by decide)
  have hi := i.isLt
  have hj := j.isLt
  exact (show _ < 196608 by omega).trans_le input

#axiomsClean original2LoadA_safe
#axiomsClean original2LoadA_reg

def original2AddrB (g i j : Nat) : Nat := g % 8 * 24576 + j * 192 + i

def original2InputB (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [192,128] :=
  fun i => (s.mem "input1" (original2AddrB cur i.1.val i.2.1.val)).read .bf16

def original2LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    {t : State Carrier // run M original2LoadB s = some t} := by
  refine ⟨s.setReg "r2_right" .bf16 [192,128] (original2InputB s cur), ?_⟩
  have addresses (i : Fin 192) (j : Fin 128) := rightTranspose192 cur i j
  simp [original2LoadB,original2Loop,original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    original2InputB,original2AddrB,addresses]
  try rfl

theorem original2LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    Original2Ready (original2LoadBRun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [original2LoadBRun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [original2LoadBRun,State.setReg,ready.group]

theorem original2LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    (original2LoadBRun M s cur ready).val.mem = s.mem := rfl

theorem original2LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur) :
    (original2LoadBRun M s cur ready).val.regs .bf16 [192,128] "r2_right" = some (original2InputB s cur) := by
  simp [original2LoadBRun,State.setReg]

theorem original2LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original2Ready s cur)
    (b : RegionName → Nat) (input : 196608 ≤ b "input1") (_inside : cur < 8) :
    Safety.traceSafeList M b original2LoadB s := by
  have addresses (i : Fin 192) (j : Fin 128) := rightTranspose192 cur i j
  simp [original2LoadB,original2Loop,original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,addresses]
  intro i j
  have hg : cur % 8 < 8 := Nat.mod_lt cur (by decide)
  have hi := i.isLt
  have hj := j.isLt
  exact (show _ < 196608 by omega).trans_le input

#axiomsClean original2LoadB_safe
#axiomsClean original2LoadB_reg


end
end VeriTile.Triton.FP.TEMlaPair.Forward
