import bench.bug_detection.tasks.moe__s16.Proofs.FP.PackSource
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertValues
namespace VeriTile.Triton.FP.MoEPacked
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (read_word)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

structure SelectRegisters (token expert : Nat) (active : Bool) (weight : Carrier) (s : State Carrier) : Prop where
  tokenReg : s.regs .nat [] "token"=some (fun _=>token)
  expertReg : s.regs .nat [] "expert"=some (fun _=>expert)
  activeReg : s.regs .bool [] "active"=some (fun _=>active)
  weightReg : s.regs .real [] "weight"=some (fun _=>weight)

def chooseSlot (M : Algebra Carrier) (tokens token expert slot : Nat) (active : Bool) (weight word : Carrier)
    (s : State Carrier) (registers : SelectRegisters token expert active weight s)
    (index : s.mem "route_index" (token*6+slot)=Cell.mk .nat slot)
    (prob : s.mem "route_prob" (token*6+slot)=Cell.mk .real word) :
    {t : State Carrier // run M (packingSlot tokens) (s.setReg "slot" .nat [] (fun _=>slot))=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [packingSlot,tokenCode,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,Option.bind,numeric,numericEq,bop,Region.cast,
    ComputeDType.eraseDType,State.setReg,registers.tokenReg,registers.expertReg,registers.activeReg,
    registers.weightReg,index,prob,read_word]
  rfl

theorem slot_registers (M : Algebra Carrier) (tokens token expert slot : Nat) (active : Bool)
    (weight word : Carrier) (s : State Carrier) (registers : SelectRegisters token expert active weight s)
    (index : s.mem "route_index" (token*6+slot)=Cell.mk .nat slot)
    (prob : s.mem "route_prob" (token*6+slot)=Cell.mk .real word) :
    SelectRegisters token expert (active || decide (slot=expert))
      (if slot=expert then M.fp32Load word else weight)
      (chooseSlot M tokens token expert slot active weight word s registers index prob).val := by
  constructor <;> simp [chooseSlot,State.setReg,registers.tokenReg,registers.expertReg,ofFloat,toFloat,
    Broadcast.leftIndex,Broadcast.rightIndex,bop,numericEq] <;> rfl

theorem slot_memory (M : Algebra Carrier) (tokens token expert slot : Nat) (active : Bool)
    (weight word : Carrier) (s : State Carrier) (registers : SelectRegisters token expert active weight s)
    (index : s.mem "route_index" (token*6+slot)=Cell.mk .nat slot)
    (prob : s.mem "route_prob" (token*6+slot)=Cell.mk .real word) :
    (chooseSlot M tokens token expert slot active weight word s registers index prob).val.mem=s.mem := rfl

theorem slot_safe (M : Algebra Carrier) (tokens token expert slot : Nat) (active : Bool)
    (weight word : Carrier) (s : State Carrier) (registers : SelectRegisters token expert active weight s)
    (index : s.mem "route_index" (token*6+slot)=Cell.mk .nat slot)
    (prob : s.mem "route_prob" (token*6+slot)=Cell.mk .real word)
    (tokenFits : token<tokens) (slotFits : slot<6)
    (b : RegionName→Nat) (hi : tokens*6≤b "route_index") (hp : tokens*6≤b "route_prob") :
    Safety.traceSafeList M b (packingSlot tokens) (s.setReg "slot" .nat [] (fun _=>slot)) := by
  simp [packingSlot,tokenCode,packCode,expertBody,originalTemplate,ComputeKernel.surfaceBody,
    Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,run,step,evalExpr,
    evalComputeOp,evalOp_unfold,Option.bind,numeric,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    State.setReg,registers.tokenReg,registers.expertReg,registers.activeReg,registers.weightReg,index,prob,read_word]
  exact ⟨Nat.lt_of_lt_of_le (by omega) hi,Nat.lt_of_lt_of_le (by omega) hp⟩

#axiomsClean slot_registers
#axiomsClean slot_memory
#axiomsClean slot_safe
end
end VeriTile.Triton.FP.MoEPacked
