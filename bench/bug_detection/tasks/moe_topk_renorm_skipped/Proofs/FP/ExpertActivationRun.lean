import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertLoadRun

namespace VeriTile.Triton.FP.MoETopKRenorm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5700000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option pp.maxSteps 5500

attribute [local irreducible] dot16 List.finRange TileShape.allIndices

def expertDotsCode := expertActivationCode.take 2
def expertPointwiseCode := expertActivationCode.drop 2

theorem activation_split : expertActivationCode=expertDotsCode++expertPointwiseCode := rfl

def expertDots (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertInputs s token slot) :
    {t : State Carrier // run (profile rest) expertDotsCode s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [expertDotsCode,expertActivationCode,expertCode,tokenCode,expertStmt,emptyLoop,program,source,ComputeKernel.surfaceBody,
    VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.Kernels.original,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,Option.bind,numeric,natLt,natLe,numericEq,
    bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    ready.input,ready.gate,ready.up,dot16_available] <;> rfl

theorem gates_register (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertInputs s token slot) :
    (expertDots rest token slot s ready).val.regs .bf16 [1,640] "g"=
      some (dotOutput rest (tokenInput s.mem token) (gateInput s.mem "gate" slot)) := by
  simp [expertDots,State.setReg]
  rfl

theorem up_register (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertInputs s token slot) :
    (expertDots rest token slot s ready).val.regs .bf16 [1,640] "u"=
      some (dotOutput rest (tokenInput s.mem token) (gateInput s.mem "up" slot)) := by
  simp [expertDots,State.setReg]
  rfl

def expertPointwise (M : Algebra Carrier) (s : State Carrier) (g u : Values Carrier .bf16 [1,640])
    (hg : s.regs .bf16 [1,640] "g"=some g) (hu : s.regs .bf16 [1,640] "u"=some u) :
    {t : State Carrier // run M expertPointwiseCode s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [expertPointwiseCode,expertActivationCode,expertCode,tokenCode,expertStmt,emptyLoop,program,source,ComputeKernel.surfaceBody,
    VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.Kernels.original,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,Option.bind,numeric,natLt,natLe,numericEq,
    bop,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,
    hg,hu] <;> rfl

private theorem seq_run {M : Algebra Carrier} {a b : List ComputeStmt} {s t u : State Carrier}
    (first : run M a s=some t) (last : run M b t=some u) : run M (a++b) s=some u := by
  rw [run_append,first]
  exact last

def activateExperts (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertInputs s token slot) :
    {t : State Carrier // run (profile rest) expertActivationCode s=some t} := by
  let dots := expertDots rest token slot s ready
  let tail := expertPointwise (profile rest) dots.val _ _ (gates_register rest token slot s ready)
    (up_register rest token slot s ready)
  refine ⟨tail.val,?_⟩
  rw [activation_split]
  exact seq_run dots.property tail.property

theorem activation_memory (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertInputs s token slot) :
    (activateExperts rest token slot s ready).val.mem=s.mem := rfl

theorem activated_registers (rest : Algebra Carrier) (token slot : Nat) (s : State Carrier)
    (ready : ExpertInputs s token slot) :
    ExpertActivated rest (activateExperts rest token slot s ready).val token slot := by
  constructor
  · constructor <;> simp [activateExperts,expertDots,expertPointwise,State.setReg,ready.axes.tokens,ready.axes.hidden,
      ready.axes.experts,ready.axes.slots,ready.axes.intermediate]
  · simp [activateExperts,expertDots,expertPointwise,State.setReg,ready.tokenIndex]
  · simp [activateExperts,expertDots,expertPointwise,State.setReg,ready.expertIndex]
  · simp [activateExperts,expertDots,expertPointwise,State.setReg,ready.routingWeight]
  · simp [activateExperts,expertDots,expertPointwise,State.setReg,expertActivation,activationValue,siluValue,dotOutput,bop,
      ofFloat,toFloat,Function.comp_apply,Broadcast.leftIndex,Broadcast.rightIndex] <;> rfl

#axiomsClean activated_registers

end
end VeriTile.Triton.FP.MoETopKRenorm
