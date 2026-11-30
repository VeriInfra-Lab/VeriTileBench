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

def original8Head := original8.surfaceBody.take 3

def original8Loop : List ComputeStmt :=
  match original8.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def original8LoadA := original8Loop.take 1
def original8LoadB := (original8Loop.drop 1).take 1
def original8Compute := original8Loop.drop 2

theorem original8_split :
    original8.surfaceBody = original8Head ++
      [.forRangeDyn "r8_group" (.constNat 0) (.constNat 8) (.constNat 1) original8Loop] := rfl

theorem original8_parts :
    original8Loop = original8LoadA ++ (original8LoadB ++ original8Compute) := rfl

structure Original8Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group" = some (fun _ => cur)

private def original8IndexState (s : State Carrier) : State Carrier :=
  ((s.setReg "r8_row" .nat [128] (fun i => i.1.val)).setReg
     "r8_col" .nat [128] (fun i => i.1.val)).setReg
     "r8_lane" .nat [128] (fun i => i.1.val)

def original8Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M original8Head s = some t} := by
  refine ⟨original8IndexState s, ?_⟩
  simp [original8Head,original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,original8IndexState]

theorem original8_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (original8Prepare M s).val := by
  constructor <;> simp [original8Prepare,original8IndexState,State.setReg]

theorem original8_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName → Nat) :
    Safety.traceSafeList M b original8Head s := by
  simp [original8Head,original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def]

def original8AddrA (g i j : Nat) : Nat := g % 8 * 16384 + i * 128 + j

def original8InputA (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "vto_copy_1" (original8AddrA cur i.1.val i.2.1.val)).read .bf16

def original8LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    {t : State Carrier // run M original8LoadA s = some t} := by
  refine ⟨s.setReg "r8_left" .bf16 [128,128] (original8InputA s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [original8LoadA,original8Loop,original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    original8InputA,original8AddrA,addresses]
  try rfl

theorem original8LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    Original8Ready (original8LoadARun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [original8LoadARun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [original8LoadARun,State.setReg,ready.group]

theorem original8LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    (original8LoadARun M s cur ready).val.mem = s.mem := rfl

theorem original8LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    (original8LoadARun M s cur ready).val.regs .bf16 [128,128] "r8_left" = some (original8InputA s cur) := by
  simp [original8LoadARun,State.setReg]

theorem original8LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "vto_copy_1") :
    Safety.traceSafeList M b original8LoadA s := by
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [original8LoadA,original8Loop,original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,addresses]
  intro i j
  have hg : cur % 8 < 8 := Nat.mod_lt cur (by decide)
  have hi := i.isLt
  have hj := j.isLt
  exact (show _ < 131072 by omega).trans_le input

#axiomsClean original8LoadA_safe
#axiomsClean original8LoadA_reg

def original8AddrB (g i j : Nat) : Nat := g % 8 * 16384 + i * 128 + j

def original8InputB (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "input2" (original8AddrB cur i.1.val i.2.1.val)).read .bf16

def original8LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    {t : State Carrier // run M original8LoadB s = some t} := by
  refine ⟨s.setReg "r8_right" .bf16 [128,128] (original8InputB s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [original8LoadB,original8Loop,original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    original8InputB,original8AddrB,addresses]
  try rfl

theorem original8LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    Original8Ready (original8LoadBRun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [original8LoadBRun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [original8LoadBRun,State.setReg,ready.group]

theorem original8LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    (original8LoadBRun M s cur ready).val.mem = s.mem := rfl

theorem original8LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur) :
    (original8LoadBRun M s cur ready).val.regs .bf16 [128,128] "r8_right" = some (original8InputB s cur) := by
  simp [original8LoadBRun,State.setReg]

theorem original8LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Original8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "input2") (_inside : cur < 8) :
    Safety.traceSafeList M b original8LoadB s := by
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [original8LoadB,original8Loop,original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,addresses]
  intro i j
  have hg : cur % 8 < 8 := Nat.mod_lt cur (by decide)
  have hi := i.isLt
  have hj := j.isLt
  exact (show _ < 131072 by omega).trans_le input

#axiomsClean original8LoadB_safe
#axiomsClean original8LoadB_reg


end
end VeriTile.Triton.FP.TEMlaPair.Forward
