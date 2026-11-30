import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Logits

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32 exp_zero maximum_row sum_row zero32 one32 inf32)
open VeriTile.Triton.FP.MoETopKRenorm (p32 Axes xValues RoutingRegisters)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

def uniformLogits : Values Carrier .real [16,128] := fun _=>value32 shiftedLogit

def lastScore := VeriTile.Triton.FP.MoETopKRenorm.scoreCode.drop 4

def selection (candidate : Bool) : List ComputeStmt :=
  (if candidate then softmaxCode else sigmoidCode) ++ lastScore

def finishRoute :=
  [VeriTile.Triton.FP.MoETopKRenorm.routingStmt] ++
    (VeriTile.Triton.FP.MoETopKRenorm.probabilityCode Bool.false ++
      ([VeriTile.Triton.FP.MoETopKRenorm.expertStmt] ++ VeriTile.Triton.FP.MoETopKRenorm.sharedCode))

theorem actual_sections (candidate : Bool) :
    (if candidate then VeriTile.Bench.BugDetection.moe_router_softmax_swap.Kernels.candidate
      else VeriTile.Bench.BugDetection.moe_router_softmax_swap.Kernels.original).surfaceBody =
      VeriTile.Triton.FP.MoETopKRenorm.setupCode ++
      (logitsCode ++ (selection candidate ++ finishRoute)) := by cases candidate <;> rfl

private theorem same_max (rest : Algebra Carrier) :
    (model rest).reduceMax p32 (shape:=[16,128]) 1 Bool.true uniformLogits =
      fun _=>value32 shiftedLogit := by
  funext i
  rcases i with ⟨row,col,last⟩
  have single : col=(0:Fin 1) := Fin.eq_zero col
  subst col
  cases last
  rw [show (model rest).reduceMax p32 = (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model
        (sigmoidRest rest)).reduceMax p32 from rfl, maximum_row]
  apply congrArg value32
  exact (by decide +kernel :
    (List.finRange 128).foldl (fun acc _=>FP.MaximumExact.maximumValue acc shiftedLogit) inf32=shiftedLogit)

def totalExponentials : FP.Value .fp32 := FP.Value.ofBits .fp32 0x43000000

private theorem sum_ones (rest : Algebra Carrier) :
    (model rest).reduceSum p32 (shape:=[16,128]) 1 Bool.true (fun _=>value32 one32) =
      fun _=>value32 totalExponentials := by
  funext i
  rcases i with ⟨row,col,last⟩
  have single : col=(0:Fin 1) := Fin.eq_zero col
  subst col
  cases last
  rw [show (model rest).reduceSum p32 = (VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.model
        (sigmoidRest rest)).reduceSum p32 from rfl, sum_row]
  apply congrArg value32
  exact (by decide +kernel :
    (List.finRange 128).foldl (fun acc _=>FP.add .ieeeValue acc one32) zero32=totalExponentials)

private theorem shift_word (rest : Algebra Carrier) :
    (model rest).binary p32 .real .sub (value32 shiftedLogit) (value32 shiftedLogit)=value32 zero32 := by
  exact congrArg value32 (by decide +kernel : FP.sub .ieeeValue shiftedLogit shiftedLogit=zero32)

private theorem zero_exp (rest : Algebra Carrier) :
    (model rest).unary p32 .exp (value32 zero32)=value32 one32 :=
  congrArg value32 (exp_zero (sigmoidRest rest))

private theorem final_score (rest : Algebra Carrier) :
    (model rest).binary p32 .real .div (value32 one32) (value32 totalExponentials)=value32 inverseExperts := by
  exact congrArg value32 (by decide +kernel : FP.div .ieeeValue one32 totalExponentials=inverseExperts)

def selectedState (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (ready : s.regs .real [16,128] "logits" = some uniformLogits) :
    {t : State Carrier // run (model rest) (selection candidate) s=some t} := by
  cases candidate
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [selection,softmaxCode,sigmoidCode,lastScore,
      VeriTile.Triton.FP.MoETopKRenorm.scoreCode,VeriTile.Triton.FP.MoETopKRenorm.program,
      VeriTile.Triton.FP.MoETopKRenorm.source,VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.Kernels.original,
      VeriTile.Bench.BugDetection.moe_router_softmax_swap.Kernels.candidate,
      ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
      Option.bind,numeric,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,TileShape.allIndices,ready]
    rfl


theorem selected_memory (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (ready : s.regs .real [16,128] "logits" = some uniformLogits) :
    (selectedState rest candidate s ready).val.mem=s.mem := by cases candidate <;> rfl

theorem selected_registers (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (input : LogitsReady rest s) (ready : s.regs .real [16,128] "logits" = some uniformLogits) :
    RoutingRegisters (selectedState rest candidate s ready).val (fun _=>value32 (uniformScore candidate)) := by
  cases candidate <;> constructor
  case false.axes | true.axes =>
    constructor <;> simp [selectedState,State.setReg,
      input.axes.tokens,input.axes.hidden,input.axes.experts,input.axes.slots,input.axes.intermediate]
  case false.x | true.x =>
    simp [selectedState,State.setReg,input.x]
  case false.lanes =>
    simp [selectedState,State.setReg]
    funext i
    simp [uniformLogits,Function.comp_apply,negative_sigmoid,uniformScore]
  case true.lanes =>
    simp [selectedState,State.setReg]
    erw [same_max rest]
    have exponents :
        (model rest).unary p32 .exp ∘
          (bop ((model rest).binary p32 .real .sub) (out := [16,128])
             Broadcast.nil.consR.consSame uniformLogits (fun _=>value32 shiftedLogit)) =
        (fun _=> value32 one32) := by
      funext i
      simp only [Function.comp_apply,bop,Broadcast.leftIndex,Broadcast.rightIndex,uniformLogits,
        shift_word,zero_exp]
    erw [exponents,sum_ones rest]
    funext i
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,final_score,uniformScore]

theorem selected_safe (rest : Algebra Carrier) (candidate : Bool) (bounds : RegionName→Nat)
    (s : State Carrier) (ready : s.regs .real [16,128] "logits" = some uniformLogits) :
    Safety.traceSafeList (model rest) bounds (selection candidate) s := by
  cases candidate <;>
    simp [selection,softmaxCode,sigmoidCode,lastScore,
      VeriTile.Triton.FP.MoETopKRenorm.scoreCode,VeriTile.Triton.FP.MoETopKRenorm.program,
      VeriTile.Triton.FP.MoETopKRenorm.source,VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.Kernels.original,
      VeriTile.Bench.BugDetection.moe_router_softmax_swap.Kernels.candidate,
      ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
      Option.bind,numeric,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
      Broadcast.leftIndex,Broadcast.rightIndex,TileShape.axisDim,TileShape.allIndices,ready,
      Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
      Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]

#axiomsClean actual_sections
#axiomsClean selected_registers
#axiomsClean selected_safe
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
