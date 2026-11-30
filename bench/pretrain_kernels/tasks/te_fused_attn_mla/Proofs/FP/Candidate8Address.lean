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

def candidate8Head := candidate8.surfaceBody.take 3

def candidate8Loop : List ComputeStmt :=
  match candidate8.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def candidate8LoadA := candidate8Loop.take 1
def candidate8LoadB := (candidate8Loop.drop 1).take 1
def candidate8Compute := candidate8Loop.drop 2

theorem candidate8_split :
    candidate8.surfaceBody = candidate8Head ++
      [.forRangeDyn "r8_group" (.constNat 0) (.constNat 8) (.constNat 1) candidate8Loop] := rfl

theorem candidate8_parts :
    candidate8Loop = candidate8LoadA ++ (candidate8LoadB ++ candidate8Compute) := rfl

structure Candidate8Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 128 "r8_row" "r8_col" "r8_lane" s
  group : s.regs .nat [] "r8_group" = some (fun _ => cur)

private def candidate8IndexState (s : State Carrier) : State Carrier :=
  ((s.setReg "r8_row" .nat [128] (fun i => i.1.val)).setReg
     "r8_col" .nat [128] (fun i => i.1.val)).setReg
     "r8_lane" .nat [128] (fun i => i.1.val)

def candidate8Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M candidate8Head s = some t} := by
  refine ⟨candidate8IndexState s, ?_⟩
  simp [candidate8Head,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,candidate8IndexState]

theorem candidate8_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 128 "r8_row" "r8_col" "r8_lane" (candidate8Prepare M s).val := by
  constructor <;> simp [candidate8Prepare,candidate8IndexState,State.setReg]

theorem candidate8_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName → Nat) :
    Safety.traceSafeList M b candidate8Head s := by
  simp [candidate8Head,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def]

def candidate8AddrA (g i j : Nat) : Nat := g % 8 * 16384 + i * 128 + j

def candidate8InputA (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "candidate_vto_copy_2" (candidate8AddrA cur i.1.val i.2.1.val)).read .bf16

def candidate8LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    {t : State Carrier // run M candidate8LoadA s = some t} := by
  refine ⟨s.setReg "r8_left" .bf16 [128,128] (candidate8InputA s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [candidate8LoadA,candidate8Loop,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    candidate8InputA,candidate8AddrA,addresses]
  try rfl

theorem candidate8LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    Candidate8Ready (candidate8LoadARun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [candidate8LoadARun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [candidate8LoadARun,State.setReg,ready.group]

theorem candidate8LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    (candidate8LoadARun M s cur ready).val.mem = s.mem := rfl

theorem candidate8LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    (candidate8LoadARun M s cur ready).val.regs .bf16 [128,128] "r8_left" = some (candidate8InputA s cur) := by
  simp [candidate8LoadARun,State.setReg]

theorem candidate8LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "candidate_vto_copy_2") :
    Safety.traceSafeList M b candidate8LoadA s := by
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [candidate8LoadA,candidate8Loop,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean candidate8LoadA_safe
#axiomsClean candidate8LoadA_reg

def candidate8AddrB (g i j : Nat) : Nat := g % 8 * 16384 + i * 128 + j

def candidate8InputB (s : State Carrier) (cur : Nat) :
    Values Carrier .bf16 [128,128] :=
  fun i => (s.mem "input2" (candidate8AddrB cur i.1.val i.2.1.val)).read .bf16

def candidate8LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    {t : State Carrier // run M candidate8LoadB s = some t} := by
  refine ⟨s.setReg "r8_right" .bf16 [128,128] (candidate8InputB s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [candidate8LoadB,candidate8Loop,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    candidate8InputB,candidate8AddrB,addresses]
  try rfl

theorem candidate8LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    Candidate8Ready (candidate8LoadBRun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [candidate8LoadBRun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [candidate8LoadBRun,State.setReg,ready.group]

theorem candidate8LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    (candidate8LoadBRun M s cur ready).val.mem = s.mem := rfl

theorem candidate8LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur) :
    (candidate8LoadBRun M s cur ready).val.regs .bf16 [128,128] "r8_right" = some (candidate8InputB s cur) := by
  simp [candidate8LoadBRun,State.setReg]

theorem candidate8LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate8Ready s cur)
    (b : RegionName → Nat) (input : 131072 ≤ b "input2") (_inside : cur < 8) :
    Safety.traceSafeList M b candidate8LoadB s := by
  have addresses (i : Fin 128) (j : Fin 128) := leftLayout128 cur i j
  simp [candidate8LoadB,candidate8Loop,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean candidate8LoadB_safe
#axiomsClean candidate8LoadB_reg


end
end VeriTile.Triton.FP.TEMlaPair.Forward
