import bench.bug_detection.tasks.moe__s16.Proofs.FP.SlotScan
import bench.bug_detection.tasks.moe__s16.Proofs.FP.Probability
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 7800000
set_option linter.unusedSimpArgs false

def resetCount (s : State Carrier) : State Carrier :=
  s.setReg "count" .nat [] (fun _=>0)

theorem initial_count (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) :
    run M (packInit tokens) s=some (resetCount s) := by
  simp [packInit,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,resetCount]

theorem initial_safe (M : Algebra Carrier) (tokens : Nat) (b : RegionName→Nat) (s : State Carrier) :
    Safety.traceSafeList M b (packInit tokens) s := by
  simp [packInit,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind]

def emptyWeight (M : Algebra Carrier) := M.literal (some .fp32) .real 0.0

def resetSelect (M : Algebra Carrier) (s : State Carrier) : State Carrier :=
  (s.setReg "active" .bool [] (fun _=>Bool.false)).setReg "weight" .real [] (fun _=>emptyWeight M)

theorem initial_select (M : Algebra Carrier) (tokens : Nat) (s : State Carrier) :
    run M (tokenInit tokens) s=some (resetSelect M s) := by
  simp [tokenInit,tokenCode,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,resetSelect,emptyWeight]
  all_goals rfl

theorem select_safe (M : Algebra Carrier) (tokens : Nat) (b : RegionName→Nat) (s : State Carrier) :
    Safety.traceSafeList M b (tokenInit tokens) s := by
  simp [tokenInit,tokenCode,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind]

def appendPacked (s : State Carrier) (count token : Nat) (active : Bool) (weight : Carrier) : State Carrier :=
  if active then
    let tokens := s.write "packed_token" count (Cell.mk .nat token)
    let weights := tokens.write "packed_weight" count (Cell.mk .real weight)
    weights.setReg "count" .nat [] (fun _=>count+1)
  else s

theorem run_append_packed (M : Algebra Carrier) (tokens token expert count : Nat)
    (active : Bool) (weight : Carrier) (s : State Carrier)
    (ready : SelectRegisters token expert active weight s)
    (current : s.regs .nat [] "count"=some (fun _=>count)) :
    run M (packWrite tokens) s=some (appendPacked s count token active weight) := by
  cases active <;>
    simp [packWrite,tokenCode,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
      run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,numeric,bop,Region.cast,
      State.setReg,State.write,store,TileShape.allIndices,State.scatter_regs,ready.activeReg,ComputeDType.eraseDType,
      ready.tokenReg,ready.weightReg,current,appendPacked]
  rfl

theorem append_packed_safe (M : Algebra Carrier) (tokens token expert count : Nat)
    (active : Bool) (weight : Carrier) (s : State Carrier)
    (ready : SelectRegisters token expert active weight s)
    (current : s.regs .nat [] "count"=some (fun _=>count))
    (b : RegionName→Nat) (ht : active = Bool.true → count<b "packed_token")
    (hw : active = Bool.true → count<b "packed_weight") :
    Safety.traceSafeList M b (packWrite tokens) s := by
  cases active <;>
    simp [packWrite,tokenCode,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
      Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,
      evalComputeOp,evalOp_unfold,Option.bind,numeric,bop,Region.cast,State.setReg,store,
      TileShape.allIndices,State.scatter_regs,State.write,ComputeDType.eraseDType,ready.activeReg,ready.tokenReg,ready.weightReg,current]
  simpa using And.intro (ht rfl) (hw rfl)

#axiomsClean initial_count
#axiomsClean initial_select
#axiomsClean run_append_packed
#axiomsClean append_packed_safe
end
end VeriTile.Triton.FP.MoEPacked
