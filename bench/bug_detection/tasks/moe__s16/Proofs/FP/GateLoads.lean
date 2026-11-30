import bench.bug_detection.tasks.moe__s16.Proofs.FP.GateOriginal
import bench.bug_detection.tasks.moe__s16.Proofs.FP.Layout
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

def packedInputCode (tokens : Nat) := (projectionTail Bool.true tokens).take 4

def gateDotAndSplit (tokens : Nat) := ((projectionTail Bool.true tokens).drop 4).take 4

def packedGateMatrix (mem : RegionName→Nat→Cell Carrier) (expert : Nat) :
    Values Carrier .bf16 [2048,1280] :=
  fun i =>
    if i.2.1.val<640 then
      (mem "gate" (expert*1310720+i.2.1.val*2048+i.1.val)).read .bf16
    else
      (mem "up" (expert*1310720+(i.2.1.val-640)*2048+i.1.val)).read .bf16

theorem packed_column_gate (mem : RegionName→Nat→Cell Carrier) (expert : Nat)
    (row : Fin 2048) (col : Fin 640) :
    packedGateMatrix mem expert (row,packedColumn (0:Fin 2) col,PUnit.unit) =
      gateMatrix mem "gate" expert (row,col,PUnit.unit) := by
  simp [packedGateMatrix,packedColumn,gateMatrix,show ((0:Fin 2).val)=0 from rfl,col.isLt]

theorem packed_column_up (mem : RegionName→Nat→Cell Carrier) (expert : Nat)
    (row : Fin 2048) (col : Fin 640) :
    packedGateMatrix mem expert (row,packedColumn (1:Fin 2) col,PUnit.unit) =
      gateMatrix mem "up" expert (row,col,PUnit.unit) := by
  have right : ¬(1*640+col.val<640) := by omega
  simp [packedGateMatrix,packedColumn,gateMatrix,show ((1:Fin 2).val)=1 from rfl,right,
    show ¬640+col.val<640 by omega,show 640+col.val-640=col.val by omega]

def packedInputs (M : Algebra Carrier) (tokens expert : Nat) (s : State Carrier)
    (ready : GateReady tokens expert s) :
    {t : State Carrier // run M (packedInputCode tokens) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [packedInputCode,projectionTail,projectionCode,branchBody,expertBody,candidateTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,Option.map,numeric,numericLt,numericLe,natLt,natLe,
    bop,Region.cast,ComputeDType.eraseDType,State.setReg,Broadcast.leftIndex,Broadcast.rightIndex,
    ready.axes.hidden,ready.expertReg,ofFloat,toFloat]
  rfl

theorem packed_input_regs (M : Algebra Carrier) (tokens expert : Nat) (s : State Carrier)
    (ready : GateReady tokens expert s) :
    (packedInputs M tokens expert s ready).val.regs .bf16 [2048,1280] "wp" =
      some (packedGateMatrix s.mem expert) := by
  simp [packedInputs,State.setReg,ofFloat,toFloat,packedGateMatrix,Broadcast.leftIndex,Broadcast.rightIndex,
    numeric,numericLt,numericLe,natLt,natLe,bop,Option.map]
  funext i
  by_cases left : i.2.1.val<640
  · simp [packedGateMatrix,left]
  · have right : 640 ≤ i.2.1.val := Nat.le_of_not_gt left
    simp [packedGateMatrix,left,right]

theorem packed_input_safe (M : Algebra Carrier) (tokens expert : Nat) (s : State Carrier)
    (ready : GateReady tokens expert s) (expertFits : expert<128)
    (b : RegionName→Nat) (hg : 167772160≤b "gate") (hu : 167772160≤b "up") :
    Safety.traceSafeList M b (packedInputCode tokens) s := by
  simp [packedInputCode,projectionTail,projectionCode,branchBody,expertBody,candidateTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,
    Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    Option.bind,Option.map,numeric,numericLt,numericLe,natLt,natLe,bop,Region.cast,ComputeDType.eraseDType,
    State.setReg,Broadcast.leftIndex,Broadcast.rightIndex,ready.axes.hidden,ready.expertReg]
  refine ⟨?_,?_⟩
  · intro r c within
    have ri := r.isLt
    have ci : c.val < 640 := within
    have upper : expert*1310720+c.val*2048+r.val < 167772160 := by omega
    exact upper.trans_le hg
  · intro r c within
    have ri := r.isLt
    have ci := c.isLt
    have upper : expert*1310720+(c.val-640)*2048+r.val < 167772160 := by omega
    exact upper.trans_le hu

#axiomsClean packed_column_gate
#axiomsClean packed_column_up
#axiomsClean packed_input_regs
#axiomsClean packed_input_safe
end
end VeriTile.Triton.FP.MoEPacked
