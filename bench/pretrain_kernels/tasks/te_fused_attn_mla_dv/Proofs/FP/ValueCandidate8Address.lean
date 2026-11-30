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

def valueCandidate8Head := Value.candidate8.surfaceBody.take 3

def valueCandidate8Loop : List ComputeStmt :=
  match Value.candidate8.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def valueCandidate8LoadA := valueCandidate8Loop.take 1
def valueCandidate8LoadB := (valueCandidate8Loop.drop 1).take 1
def valueCandidate8Compute := valueCandidate8Loop.drop 2

theorem valueCandidate8_split :
    Value.candidate8.surfaceBody = valueCandidate8Head ++
      [.forRangeDyn "r8_group" (.constNat 0) (.constNat 8) (.constNat 1) valueCandidate8Loop] := rfl

theorem valueCandidate8_parts :
    valueCandidate8Loop = valueCandidate8LoadA ++ (valueCandidate8LoadB ++ valueCandidate8Compute) := rfl

structure ValueCandidate8Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group" = some (fun _ => cur)

private def valueCandidate8IndexState (s : State Carrier) : State Carrier :=
  ((s.setReg "r8_row" .nat [128] (fun i => i.1.val)).setReg
     "r8_col" .nat [128] (fun i => i.1.val)).setReg
     "r8_lane" .nat [128] (fun i => i.1.val)

def valueCandidate8Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M valueCandidate8Head s = some t} := by
  refine ⟨valueCandidate8IndexState s, ?_⟩
  simp [valueCandidate8Head,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,valueCandidate8IndexState]

theorem valueCandidate8_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (valueCandidate8Prepare M s).val := by
  constructor <;> simp [valueCandidate8Prepare,valueCandidate8IndexState,State.setReg]

theorem valueCandidate8_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName → Nat) :
    Safety.traceSafeList M b valueCandidate8Head s := by
  simp [valueCandidate8Head,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def]

def valueCandidate8AddrA (g i j : Nat) : Nat := g % 8 * 16384 + j * 128 + i

def valueCandidate8InputA (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "candidate_vto_copy_2" (valueCandidate8AddrA cur i.1.val i.2.1.val)).read .bf16

def valueCandidate8LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    {t : State Carrier // run M valueCandidate8LoadA s = some t} := by
  refine ⟨s.setReg "r8_left" .bf16 [128,128] (valueCandidate8InputA s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur j i
  simp [valueCandidate8LoadA,valueCandidate8Loop,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    valueCandidate8InputA,valueCandidate8AddrA,addresses]
  try rfl

theorem valueCandidate8LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    ValueCandidate8Ready (valueCandidate8LoadARun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [valueCandidate8LoadARun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [valueCandidate8LoadARun,State.setReg,ready.group]

theorem valueCandidate8LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    (valueCandidate8LoadARun M s cur ready).val.mem = s.mem := rfl

theorem valueCandidate8LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    (valueCandidate8LoadARun M s cur ready).val.regs .bf16 [128,128] "r8_left" = some (valueCandidate8InputA s cur) := by
  simp [valueCandidate8LoadARun,State.setReg]

theorem valueCandidate8LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "candidate_vto_copy_2") :
    Safety.traceSafeList M b valueCandidate8LoadA s := by
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur j i
  simp [valueCandidate8LoadA,valueCandidate8Loop,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean valueCandidate8LoadA_safe
#axiomsClean valueCandidate8LoadA_reg

def valueCandidate8AddrB (g i j : Nat) : Nat := g % 8 / 4 * 65536 + i * 512 + g % 4 * 128 + j

def valueCandidate8InputB (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "input2" (valueCandidate8AddrB cur i.1.val i.2.1.val)).read .bf16

def valueCandidate8LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    {t : State Carrier // run M valueCandidate8LoadB s = some t} := by
  refine ⟨s.setReg "r8_right" .bf16 [128,128] (valueCandidate8InputB s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := valueRightLayout cur i j
  simp [valueCandidate8LoadB,valueCandidate8Loop,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    valueCandidate8InputB,valueCandidate8AddrB,addresses]
  try rfl

theorem valueCandidate8LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    ValueCandidate8Ready (valueCandidate8LoadBRun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [valueCandidate8LoadBRun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [valueCandidate8LoadBRun,State.setReg,ready.group]

theorem valueCandidate8LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    (valueCandidate8LoadBRun M s cur ready).val.mem = s.mem := rfl

theorem valueCandidate8LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur) :
    (valueCandidate8LoadBRun M s cur ready).val.regs .bf16 [128,128] "r8_right" = some (valueCandidate8InputB s cur) := by
  simp [valueCandidate8LoadBRun,State.setReg]

theorem valueCandidate8LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : ValueCandidate8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "input2") (_inside : cur < 8) :
    Safety.traceSafeList M b valueCandidate8LoadB s := by
  have addresses (i : Fin 128) (j : Fin 128) := valueRightLayout cur i j
  simp [valueCandidate8LoadB,valueCandidate8Loop,Value.candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean valueCandidate8LoadB_safe
#axiomsClean valueCandidate8LoadB_reg


end
end VeriTile.Triton.FP.TEMlaPair.Forward
