import bench.bug_detection.tasks.moe_capacity_drop.Proofs.FP.Loads
import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Store

namespace VeriTile.Triton.FP.MoECapacityDrop
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
open VeriTile.Bench.BugDetection.moe_capacity_drop
open VeriTile.Triton.FP.MoETopKRenorm (Axes p32 expertOffset expert_offset_injective emptyLoop)
open VeriTile.Triton.FP.MoEProbabilitiesOnInput (combineTiles previousTile writeRow)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false

attribute [local irreducible] TileShape.allIndices List.finRange

def weightedTile (M : Algebra Carrier) (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) :
    Values Carrier .bf16 [1,2048] :=
  fun i => M.cast none .bf16 .bf16 (M.binary p32 .bf16 .mul weight (delta i))

def keptOutput (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) : Values Carrier .bf16 [1,2048] :=
  let previous := previousTile s token
  let combined := combineTiles M previous (weightedTile M delta weight)
  fun i=>if active then combined i else previous i

def storeRegisters (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) : State Carrier :=
  let weighted := weightedTile M delta weight
  let previous := previousTile s token
  let combined := combineTiles M previous weighted
  let next := keptOutput M s token active delta weight
  (((s.setReg "y" .bf16 [1,2048] weighted).setReg "out" .bf16 [1,2048] previous).setReg
    "y" .bf16 [1,2048] combined).setReg "y" .bf16 [1,2048] next

def storeState (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) : State Carrier :=
  writeRow (storeRegisters M s token active delta weight) token (keptOutput M s token active delta weight)

theorem write_run (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier)
    (hh : s.regs .nat [2048] "h"=some (fun i=>i.1.val))
    (ht : s.regs .nat [] "token"=some (fun _=>token))
    (ha : s.regs .bool [] "active"=some (fun _=>active))
    (hw : s.regs .bf16 [] "weight"=some (fun _=>weight))
    (hy : s.regs .bf16 [1,2048] "y"=some delta) :
    run M storeCode s=some (storeState M s token active delta weight) := by
  simp [storeCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,
    Broadcast.leftIndex,Broadcast.rightIndex,ComputeDType.eraseDType,TileShape.axisDim,
    hh,ht,ha,hw,hy,storeState,writeRow,storeRegisters,keptOutput,previousTile,combineTiles,weightedTile,expertOffset,
    store,State.scatter_regs,toFloat,ofFloat,Function.comp_apply] <;> rfl

theorem write_safe (M : Algebra Carrier) (s : State Carrier) (token : Nat) (tokenInside : token<16)
    (b : RegionName → Nat) (bound : 32768≤b "out") (active : Bool) (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier)
    (hh : s.regs .nat [2048] "h"=some (fun i=>i.1.val))
    (ht : s.regs .nat [] "token"=some (fun _=>token))
    (ha : s.regs .bool [] "active"=some (fun _=>active))
    (hw : s.regs .bf16 [] "weight"=some (fun _=>weight))
    (hy : s.regs .bf16 [1,2048] "y"=some delta) :
    Safety.traceSafeList M b storeCode s := by
  simp [storeCode,slots,tokens,candidateExperts,emptyLoop,candidateCode,Kernels.candidate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,evalComputeOp,
    evalOp_unfold,Option.bind,State.setReg,numeric,bop,Region.cast,Broadcast.leftIndex,Broadcast.rightIndex,
    ComputeDType.eraseDType,TileShape.axisDim,hh,ht,ha,hw,hy,store,State.scatter_regs]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i; have hi:=i.isLt; exact Nat.lt_of_lt_of_le (by omega) bound)
    | (intro i j; have hi:=i.isLt; have hj:=j.isLt; exact Nat.lt_of_lt_of_le (by omega) bound)

theorem write_result (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) (column : Fin 2048) :
    (storeState M s token active delta weight).mem "out" (token*2048+column.val)=
      Cell.mk .bf16 (keptOutput M s token active delta weight (0,column,PUnit.unit)) :=
  State.scatter_readback "out" (expertOffset token) (fun i=>Cell.mk .bf16 (keptOutput M s token active delta weight i))
    (storeRegisters M s token active delta weight) (0,column,PUnit.unit) (expert_offset_injective token)

theorem write_frame (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) (r : RegionName) (i : Nat)
    (outside : r≠"out" ∨ ∀ j : Fin 2048, i≠token*2048+j.val) :
    (storeState M s token active delta weight).mem r i=s.mem r i := by
  unfold storeState writeRow
  apply State.scatter_frame
  exact outside.imp_right fun h j _=>h j.2.1

theorem write_regs (M : Algebra Carrier) (s : State Carrier) (token : Nat) (active : Bool)
    (delta : Values Carrier .bf16 [1,2048]) (weight : Carrier) (dtype : TileDType) (shape : TileShape) (name : RegName)
    (old : name≠"out") (new : name≠"y") :
    (storeState M s token active delta weight).regs dtype shape name=s.regs dtype shape name := by
  simp [storeState,writeRow,storeRegisters,State.scatter_regs,State.setReg,old,new]

#axiomsClean write_run
#axiomsClean write_safe
#axiomsClean write_result
#axiomsClean write_frame
end
end VeriTile.Triton.FP.MoECapacityDrop
