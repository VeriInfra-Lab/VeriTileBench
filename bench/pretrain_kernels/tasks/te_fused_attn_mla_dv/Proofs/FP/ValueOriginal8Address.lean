import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Source
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ValueBatchLayout

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def valueOriginal8Head := Value.original8.surfaceBody.take 3

def valueOriginal8Loop : List ComputeStmt :=
  match Value.original8.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def valueOriginal8LoadA := valueOriginal8Loop.take 1
def valueOriginal8LoadB := (valueOriginal8Loop.drop 1).take 1
def valueOriginal8Compute := valueOriginal8Loop.drop 2

theorem valueOriginal8_split :
    Value.original8.surfaceBody = valueOriginal8Head ++
      [.forRangeDyn "r8_group" (.constNat 0) (.constNat 8) (.constNat 1) valueOriginal8Loop] := rfl

theorem valueOriginal8_parts :
    valueOriginal8Loop = valueOriginal8LoadA ++ (valueOriginal8LoadB ++ valueOriginal8Compute) := rfl

structure ValueOriginal8Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group" = some (fun _ => cur)

private def valueOriginal8IndexState (s : State Carrier) : State Carrier :=
  ((s.setReg "r8_row" .nat [128] (fun i => i.1.val)).setReg
     "r8_col" .nat [128] (fun i => i.1.val)).setReg
     "r8_lane" .nat [128] (fun i => i.1.val)

def valueOriginal8Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M valueOriginal8Head s = some t} := by
  refine ⟨valueOriginal8IndexState s, ?_⟩
  simp [valueOriginal8Head,Value.original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,valueOriginal8IndexState]

theorem valueOriginal8_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (valueOriginal8Prepare M s).val := by
  constructor <;> simp [valueOriginal8Prepare,valueOriginal8IndexState,State.setReg]

theorem valueOriginal8_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName → Nat) :
    Safety.traceSafeList M b valueOriginal8Head s := by
  simp [valueOriginal8Head,Value.original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def]

def valueOriginal8AddrA (g i j : Nat) : Nat := g % 8 * 16384 + j * 128 + i

def valueOriginal8InputA (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "vto_copy_1" (valueOriginal8AddrA cur i.1.val i.2.1.val)).read .bf16

def valueOriginal8LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    {t : State Carrier // run M valueOriginal8LoadA s = some t} := by
  refine ⟨s.setReg "r8_left" .bf16 [128,128] (valueOriginal8InputA s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur j i
  simp [valueOriginal8LoadA,valueOriginal8Loop,Value.original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    valueOriginal8InputA,valueOriginal8AddrA,addresses]
  try rfl

theorem valueOriginal8LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    ValueOriginal8Ready (valueOriginal8LoadARun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [valueOriginal8LoadARun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [valueOriginal8LoadARun,State.setReg,ready.group]

theorem valueOriginal8LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    (valueOriginal8LoadARun M s cur ready).val.mem = s.mem := rfl

theorem valueOriginal8LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    (valueOriginal8LoadARun M s cur ready).val.regs .bf16 [128,128] "r8_left" = some (valueOriginal8InputA s cur) := by
  simp [valueOriginal8LoadARun,State.setReg]

theorem valueOriginal8LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "vto_copy_1") :
    Safety.traceSafeList M b valueOriginal8LoadA s := by
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur j i
  simp [valueOriginal8LoadA,valueOriginal8Loop,Value.original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean valueOriginal8LoadA_safe
#axiomsClean valueOriginal8LoadA_reg

def valueOriginal8AddrB (g i j : Nat) : Nat := g % 8 / 4 * 65536 + i * 512 + g % 4 * 128 + j

def valueOriginal8InputB (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "input2" (valueOriginal8AddrB cur i.1.val i.2.1.val)).read .bf16

def valueOriginal8LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    {t : State Carrier // run M valueOriginal8LoadB s = some t} := by
  refine ⟨s.setReg "r8_right" .bf16 [128,128] (valueOriginal8InputB s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := valueRightLayout cur i j
  simp [valueOriginal8LoadB,valueOriginal8Loop,Value.original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    valueOriginal8InputB,valueOriginal8AddrB,addresses]
  try rfl

theorem valueOriginal8LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    ValueOriginal8Ready (valueOriginal8LoadBRun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [valueOriginal8LoadBRun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [valueOriginal8LoadBRun,State.setReg,ready.group]

theorem valueOriginal8LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    (valueOriginal8LoadBRun M s cur ready).val.mem = s.mem := rfl

theorem valueOriginal8LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur) :
    (valueOriginal8LoadBRun M s cur ready).val.regs .bf16 [128,128] "r8_right" = some (valueOriginal8InputB s cur) := by
  simp [valueOriginal8LoadBRun,State.setReg]

theorem valueOriginal8LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueOriginal8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "input2") (_inside : cur < 8) :
    Safety.traceSafeList M b valueOriginal8LoadB s := by
  have addresses (i : Fin 128) (j : Fin 128) := valueRightLayout cur i j
  simp [valueOriginal8LoadB,valueOriginal8Loop,Value.original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean valueOriginal8LoadB_safe
#axiomsClean valueOriginal8LoadB_reg


end
end VeriTile.Triton.FP.TEMlaPair.Forward
