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

def candidate2Head := candidate2.surfaceBody.take 3

def candidate2Loop : List ComputeStmt :=
  match candidate2.surfaceBody[3]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def candidate2LoadA := candidate2Loop.take 1
def candidate2LoadB := (candidate2Loop.drop 1).take 1
def candidate2Compute := candidate2Loop.drop 2

theorem candidate2_split :
    candidate2.surfaceBody = candidate2Head ++
      [.forRangeDyn "r2_group" (.constNat 0) (.constNat 8) (.constNat 1) candidate2Loop] := rfl

theorem candidate2_parts :
    candidate2Loop = candidate2LoadA ++ (candidate2LoadB ++ candidate2Compute) := rfl

structure Candidate2Ready (s : State Carrier) (cur : Nat) : Prop where
  axes : DotAxes 192 "r2_row" "r2_col" "r2_lane" s
  group : s.regs .nat [] "r2_group" = some (fun _ => cur)

private def candidate2IndexState (s : State Carrier) : State Carrier :=
  ((s.setReg "r2_row" .nat [128] (fun i => i.1.val)).setReg
     "r2_col" .nat [128] (fun i => i.1.val)).setReg
     "r2_lane" .nat [192] (fun i => i.1.val)

def candidate2Prepare (M : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run M candidate2Head s = some t} := by
  refine ⟨candidate2IndexState s, ?_⟩
  simp [candidate2Head,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,candidate2IndexState]

theorem candidate2_axes (M : Algebra Carrier) (s : State Carrier) :
    DotAxes 192 "r2_row" "r2_col" "r2_lane" (candidate2Prepare M s).val := by
  constructor <;> simp [candidate2Prepare,candidate2IndexState,State.setReg]

theorem candidate2_setup_safe (M : Algebra Carrier) (s : State Carrier) (b : RegionName → Nat) :
    Safety.traceSafeList M b candidate2Head s := by
  simp [candidate2Head,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def]

def candidate2AddrA (g i j : Nat) : Nat := g % 8 * 24576 + i * 192 + j

def candidate2InputA (M : Algebra Carrier) (s : State Carrier) (cur : Nat) :
    Values Carrier .real [128,192] :=
  fun i => M.fp32Load ((s.mem "candidate_vto_copy" (candidate2AddrA cur i.1.val i.2.1.val)).read .real)

def candidate2LoadARun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    {t : State Carrier // run M candidate2LoadA s = some t} := by
  refine ⟨s.setReg "r2_left" .real [128,192] (candidate2InputA M s cur), ?_⟩
  have addresses (i : Fin 128) (j : Fin 192) := leftLayout192 cur i j
  simp [candidate2LoadA,candidate2Loop,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    candidate2InputA,candidate2AddrA,addresses]
  try rfl

theorem candidate2LoadA_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    Candidate2Ready (candidate2LoadARun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [candidate2LoadARun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [candidate2LoadARun,State.setReg,ready.group]

theorem candidate2LoadA_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    (candidate2LoadARun M s cur ready).val.mem = s.mem := rfl

theorem candidate2LoadA_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    (candidate2LoadARun M s cur ready).val.regs .real [128,192] "r2_left" = some (candidate2InputA M s cur) := by
  simp [candidate2LoadARun,State.setReg]

theorem candidate2LoadA_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur)
    (b : RegionName → Nat) (input : 196608 ≤ b "candidate_vto_copy") :
    Safety.traceSafeList M b candidate2LoadA s := by
  have addresses (i : Fin 128) (j : Fin 192) := leftLayout192 cur i j
  simp [candidate2LoadA,candidate2Loop,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean candidate2LoadA_safe
#axiomsClean candidate2LoadA_reg

def candidate2AddrB (g i j : Nat) : Nat := g % 8 * 24576 + j * 192 + i

theorem candidate2_b_bound (g : Nat) (i : Fin 192) (j : Fin 128) :
    candidate2AddrB g i.val j.val < 196608 := by
  have hg : g % 8 < 8 := Nat.mod_lt g (by decide)
  have hi := i.isLt
  have hj := j.isLt
  unfold candidate2AddrB
  omega

#axiomsClean candidate2_b_bound

def candidate2InputB (M : Algebra Carrier) (s : State Carrier) (cur : Nat) :
    Values Carrier .real [192,128] :=
  fun i => M.fp32Load ((s.mem "candidate_vto_copy_1" (candidate2AddrB cur i.1.val i.2.1.val)).read .real)

def candidate2LoadBRun (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    {t : State Carrier // run M candidate2LoadB s = some t} := by
  refine ⟨s.setReg "r2_right" .real [192,128] (candidate2InputB M s cur), ?_⟩
  have addresses (i : Fin 192) (j : Fin 128) := rightTranspose192 cur i j
  simp [candidate2LoadB,candidate2Loop,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,Option.map,State.setReg,numeric,bop,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    TileShape.axisDim,integralMod,integralFloorDiv,ready.axes.row,ready.axes.col,ready.axes.lane,ready.group,
    candidate2InputB,candidate2AddrB,addresses]
  try rfl

theorem candidate2LoadB_ready (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    Candidate2Ready (candidate2LoadBRun M s cur ready).val cur := by
  constructor
  · constructor <;> simp [candidate2LoadBRun,State.setReg,ready.axes.row,ready.axes.col,ready.axes.lane]
  · simp [candidate2LoadBRun,State.setReg,ready.group]

theorem candidate2LoadB_mem (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    (candidate2LoadBRun M s cur ready).val.mem = s.mem := rfl

theorem candidate2LoadB_reg (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur) :
    (candidate2LoadBRun M s cur ready).val.regs .real [192,128] "r2_right" = some (candidate2InputB M s cur) := by
  simp [candidate2LoadBRun,State.setReg]

theorem candidate2LoadB_safe (M : Algebra Carrier) (s : State Carrier) (cur : Nat) (ready : Candidate2Ready s cur)
    (b : RegionName → Nat) (input : 196608 ≤ b "candidate_vto_copy_1") (_inside : cur < 8) :
    Safety.traceSafeList M b candidate2LoadB s := by
  have addresses (i : Fin 192) (j : Fin 128) := rightTranspose192 cur i j
  simp [candidate2LoadB,candidate2Loop,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,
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

#axiomsClean candidate2LoadB_safe
#axiomsClean candidate2LoadB_reg


end
end VeriTile.Triton.FP.TEMlaPair.Forward
