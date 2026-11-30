import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Seed
import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.ExpertLoops
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.SharedOutput

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16)
open VeriTile.Triton.FP.MoETopKRenorm
  (Bounds Axes p32 RoutingRegisters xValues xWord read_word probStage probability_frame probability_axes
    probability_safe probabilityRegs probabilityState matrixScatter setupStage setup_axes setup_memory setup_safe
    zero_tile cleared sharedStage sharedValue shared_read shared_safe SharedReady append_run append_safe)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 12500000

def kernel (candidate : Bool) : ComputeKernel :=
  if candidate then VeriTile.Bench.BugDetection.moe_router_softmax_swap.Kernels.candidate
  else VeriTile.Bench.BugDetection.moe_router_softmax_swap.Kernels.original

private theorem after_probability (rest : Algebra Carrier) (candidate : Bool) (s t : State Carrier)
    (ready : RoutingRegisters s (remainingWords candidate 6)) (sample : Payload s.mem)
    (routed : Routed candidate s.mem 6) (seeding : SeedFacts (model rest) s t) :
    DispatchReady candidate t := by
  have frame := seeding.frame
  have memoryX : xValues t.mem=xValues s.mem := by
    funext i
    unfold xValues
    exact congrArg (Cell.read .bf16) (frame "x" _ (by decide) (by decide))
  constructor
  · exact ⟨seeding.axes,seeding.input.trans (ready.x.trans (congrArg some memoryX.symm))⟩
  · exact preserve_payload s.mem t.mem sample (fun r i out _ _ prob=>frame r i out prob)
  · constructor
    · intro i j h
      exact (frame "route_index" _ (by decide) (by decide)).trans (routed.index i j h)
    · intro i j h
      exact (frame "route_score" _ (by decide) (by decide)).trans (routed.score i j h)
  · intro i j
    exact (seeding.weights i j).trans
      (congrArg (Cell.mk .bf16) (probability_word rest candidate s routed (i,j,PUnit.unit)))

private theorem shared_preserves (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (ready : SharedReady s) (sample : Payload s.mem)
    (value : s.mem "out" 0=Cell.mk .bf16 (value16 (uniformWeight candidate))) :
    (sharedStage (sigmoidRest rest) s ready).val.mem "out" 0=Cell.mk .bf16 (value16 (uniformWeight candidate)) := by
  rw [shared_read]
  unfold sharedValue
  have loc : (0 : Fin 16).val*2048+(0 : Fin 2048).val=0 := rfl
  have idCast (a : Carrier) : (model rest).cast none .bf16 .bf16 a=a := rfl
  have add (a b : FP.Value .bf16) :
      (model rest).binary p32 .bf16 .add (value16 a) (value16 b)=value16 (FP.add .ieeeValue a b) := rfl
  have sum : FP.add .ieeeValue (uniformWeight candidate) zero16=uniformWeight candidate := by
    cases candidate <;> decide +kernel
  simp only [loc,value,read_word,payload_shared_zero rest s.mem sample,idCast,add,sum]

attribute [local irreducible] sharedStage in
theorem run_source (rest : Algebra Carrier) (candidate : Bool) (bounds : RegionName → Nat)
    (valid : Bounds bounds) (s : State Carrier) (sample : Payload s.mem)
    (router : ∀ i, s.mem "router" i=Cell.mk .real (value32 (routerWord i))) :
    ∃ t, run (model rest) (kernel candidate).surfaceBody s=some t ∧
      Safety.traceSafeList (model rest) bounds (kernel candidate).surfaceBody s ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (uniformWeight candidate)) := by
  let first := setupStage (model rest) s
  have axes := setup_axes (model rest) s
  let logits := logitStage rest first.val axes
  have ready := logit_registers rest first.val axes
  have logitsMem : logits.val.mem=s.mem := (logit_memory rest first.val axes).trans (setup_memory (model rest) s)
  have originalX (i : Nat) : s.mem "x" i=Cell.mk .bf16 (value16 (xWord i)) := sample.token i
  have witnesses : logitValues rest logits.val.mem=uniformLogits := by
    rw [logitsMem]
    exact exact_logit rest s.mem originalX router
  have logitsRegister : logits.val.regs .real [16,128] "logits" = some uniformLogits :=
    ready.logit.trans (congrArg some witnesses)
  let selected := selectedState rest candidate logits.val logitsRegister
  have selectedMem : selected.val.mem=s.mem := (selected_memory rest candidate logits.val logitsRegister).trans logitsMem
  have selectedRegs : RoutingRegisters selected.val (remainingWords candidate 0) := by
    simpa only [remainingWords,routeWord,Nat.not_lt_zero,if_false] using
      selected_registers rest candidate logits.val ready logitsRegister
  obtain ⟨chosen,chooseRun,chooseSafe,chooseRegs,chosenScores,chooseFrame⟩ :=
    run_routing rest candidate bounds valid.index valid.score selected.val selectedRegs
  have chosenSample : Payload chosen.mem :=
    preserve_payload s.mem chosen.mem sample (fun r i _ hi hs _=>
      (chooseFrame r i hi hs).trans (congrFun (congrFun selectedMem r) i))
  obtain ⟨seeded,seedRun,seedSafe,seeding⟩ :=
    seed_result (model rest) bounds chosen chooseRegs.axes valid.score valid.probability valid.output
  have dispatch := after_probability rest candidate chosen seeded chooseRegs chosenSample chosenScores seeding
  have clear : ∀ j : Fin 16, cleared seeded.mem j := by
    intro j col
    exact (seeding.output j col).trans
      (congrArg (Cell.mk .bf16) (zero_tile (sigmoidRest rest) (j,col,PUnit.unit)))
  obtain ⟨experts,expertRun,expertSafe,expertRegs,expertWord⟩ :=
    run_experts rest candidate bounds valid seeded dispatch clear
  unfold holdsWord at expertWord
  rw [Nat.zero_mul] at expertWord
  let shared := sharedStage (sigmoidRest rest) experts expertRegs.shared
  refine ⟨shared.val,?_,?_,?_⟩
  · rw [kernel,actual_sections]
    exact append_run _ _ _ _ _ _ first.property
      (append_run _ _ _ _ _ _ logits.property
        (append_run _ _ _ _ _ _ selected.property
          (append_run _ _ _ _ _ _ chooseRun
            (append_run _ _ _ _ _ _ seedRun
              (append_run _ _ _ _ _ _ expertRun shared.property)))))
  · rw [kernel,actual_sections]
    refine append_safe _ _ _ _ _ _ first.property (setup_safe (model rest) bounds s) ?_
    refine append_safe _ _ _ _ _ _ logits.property (logit_safe rest bounds valid.token valid.router first.val axes) ?_
    refine append_safe _ _ _ _ _ _ selected.property (selected_safe rest candidate bounds logits.val logitsRegister) ?_
    refine append_safe _ _ _ _ _ _ chooseRun chooseSafe ?_
    refine append_safe _ _ _ _ _ _ seedRun seedSafe ?_
    exact append_safe _ _ _ _ _ _ expertRun expertSafe
      (shared_safe (sigmoidRest rest) bounds experts expertRegs.shared valid.sharedGate valid.sharedUp valid.sharedDown valid.output)
  · exact shared_preserves rest candidate experts expertRegs.shared expertRegs.sample expertWord

#axiomsClean run_source
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
