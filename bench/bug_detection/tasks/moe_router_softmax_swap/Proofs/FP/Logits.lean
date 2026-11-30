import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Uniform
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.ReductionRows

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32 one16 zero16 one32 zero32 widen_one widen_zero zero_add_zero fold_fixed)
open VeriTile.Triton.FP.MoETopKRenorm (p32 Axes xValues widenX routerValues xWord read_word)
open VeriTile.Triton.FP.OnlineSoftmax (dot32)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

/-- At the witnessed input, sigmoid rounds to zero by uniform_sigmoid_interval.
The same backend interprets both launches. The residual algebra supplies the
remaining primitive values. -/
def sigmoidRest (rest : Algebra Carrier) : Algebra Carrier :=
  { rest with unary := fun p op v => match op with
    | .sigmoid => if v.2=shiftedLogit then value32 zero else rest.unary p op v
    | _ => rest.unary p op v }

abbrev model (rest : Algebra Carrier) := VeriTile.Triton.FP.MoETopKRenorm.profile (sigmoidRest rest)

theorem negative_sigmoid (rest : Algebra Carrier) :
    (model rest).unary p32 .sigmoid (value32 shiftedLogit)=value32 zero := by
  change
    (if shiftedLogit=zero32 ∨ shiftedLogit=VeriTile.Triton.FP.MoETopKRenorm.tiny32 then
      value32 (FP.div .ieeeValue one32 (FP.add .ieeeValue one32 one32)) else
      (sigmoidRest rest).unary p32 .sigmoid (value32 shiftedLogit))=_
  rw [if_neg (show ¬ (shiftedLogit=zero32 ∨ shiftedLogit=VeriTile.Triton.FP.MoETopKRenorm.tiny32) by decide)]
  change (if shiftedLogit=shiftedLogit then value32 zero else rest.unary p32 .sigmoid (value32 shiftedLogit))=_
  rw [if_pos rfl]

def logitValues (rest : Algebra Carrier) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [16,128] :=
  dot32 (widenX (model rest) mem) (routerValues (model rest) mem)

structure LogitsReady (rest : Algebra Carrier) (s : State Carrier) : Prop where
  axes : Axes s
  x : s.regs .bf16 [16,2048] "x"=some (xValues s.mem)
  logit : s.regs .real [16,128] "logits"=some (logitValues rest s.mem)

def logitStage (rest : Algebra Carrier) (s : State Carrier) (ready : Axes s) :
    {t : State Carrier // run (model rest) logitsCode s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [logitsCode,VeriTile.Triton.FP.MoETopKRenorm.scoreCode,
    VeriTile.Triton.FP.MoETopKRenorm.program,VeriTile.Triton.FP.MoETopKRenorm.source,
    VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.Kernels.original,
    ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,Option.bind,numeric,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,ready.tokens,ready.hidden,ready.experts,
    VeriTile.Triton.FP.MoETopKRenorm.dot32_available]
  rfl

theorem logit_memory (rest : Algebra Carrier) (s : State Carrier) (ready : Axes s) :
    (logitStage rest s ready).val.mem=s.mem := rfl

theorem logit_registers (rest : Algebra Carrier) (s : State Carrier) (ready : Axes s) :
    LogitsReady rest (logitStage rest s ready).val := by
  constructor
  · constructor <;> simp [logitStage,State.setReg,ready.tokens,ready.hidden,ready.experts,ready.slots,ready.intermediate]
  · simp [logitStage,State.setReg,xValues,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,bop] <;> rfl
  · simp [logitStage,State.setReg,logitValues,xValues,widenX,routerValues,Broadcast.leftIndex,Broadcast.rightIndex,
      ofFloat,toFloat,bop,Function.comp_apply] <;> rfl

theorem logit_safe (rest : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 32768≤bounds "x") (hr : 262144≤bounds "router") (s : State Carrier) (ready : Axes s) :
    Safety.traceSafeList (model rest) bounds logitsCode s := by
  simp [logitsCode,VeriTile.Triton.FP.MoETopKRenorm.scoreCode,
    VeriTile.Triton.FP.MoETopKRenorm.program,VeriTile.Triton.FP.MoETopKRenorm.source,
    VeriTile.Bench.BugDetection.moe_topk_renorm_skipped.Kernels.original,
    ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,run,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,TileShape.axisDim,
    ready.tokens,ready.hidden,ready.experts,VeriTile.Triton.FP.MoETopKRenorm.dot32_available]
  all_goals try simp only [Safety.safeOp.eq_def]
  all_goals repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hx)
    | (intro i j; have a := i.isLt; have b := j.isLt; exact Nat.lt_of_lt_of_le (by omega) hr)

theorem exact_logit (rest : Algebra Carrier) (mem : RegionName→Nat→Cell Carrier)
    (token : ∀ i, mem "x" i=Cell.mk .bf16 (value16 (xWord i)))
    (router : ∀ i, mem "router" i=Cell.mk .real (value32 (routerWord i))) :
    logitValues rest mem = fun _ => value32 shiftedLogit := by
  funext t
  rcases t with ⟨row,col,restIndex⟩
  cases restIndex
  have a (i : Fin 2048) : (widenX (model rest) mem (row,i,PUnit.unit)).2 =
      (if i.val=0 then one32 else zero32) := by
    have pos := i.isLt
    have key : (row.val*2048+i.val)%2048=i.val := by omega
    have widening (v : FP.Value .bf16) :
        ((model rest).cast p32 .bf16 .real (value16 v)).2=FP.cast .fp32 .ieeeValue v := rfl
    simp only [widenX,xValues,token,read_word,xWord,key]
    by_cases present : i.val=0
    · simp only [present,if_true,widening,widen_one]
    · simp only [present,if_false,widening,widen_zero]
  have b (i : Fin 2048) : (routerValues (model rest) mem (i,col,PUnit.unit)).2 =
      (if i.val=0 then shiftedLogit else zero) := by
    have pos := i.isLt
    have key : (col.val*2048+i.val)%2048=i.val := by omega
    simp only [routerValues,router,read_word,routerWord,key]
    rfl
  unfold logitValues dot32
  apply congrArg value32
  rw [List.finRange_succ,List.foldl_cons,a,b]
  have first : FP.add .ieeeValue zero32 (FP.mul .ieeeValue one32 shiftedLogit)=shiftedLogit := by decide +kernel
  simp only [Fin.val_zero,if_true,first,List.foldl_map]
  apply fold_fixed
  intro i _
  rw [a,b]
  simp only [Fin.val_succ,Nat.succ_ne_zero,if_false]
  exact (by decide +kernel : FP.add .ieeeValue shiftedLogit (FP.mul .ieeeValue zero32 zero)=shiftedLogit)

#axiomsClean negative_sigmoid
#axiomsClean logit_safe
#axiomsClean exact_logit
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
