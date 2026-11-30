import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.Payload
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertMemory
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertSafety
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ExpertValues
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.Shared

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MoETopKRenorm (Bounds SharedReady outputAfter p32 read_word expertCode Dispatch expertLoad loaded_registers activateExperts activated_registers finishExpert activation_memory load_memory finish_frame finish_written preserve_x_finish preserve_x_activate preserve_x_load xValues finish_axes finish_token expert_split append_run append_safe expert_load_safe expert_activation_safe expert_finish_safe)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6800000
set_option linter.unusedSimpArgs false

structure DispatchReady (candidate : Bool) (s : State Carrier) : Prop where
  shared : SharedReady s
  sample : Payload s.mem
  routed : Routed candidate s.mem 6
  probability : ∀ (i : Fin 16) (j : Fin 6),
    s.mem "route_prob" (i.val*6+j.val)=Cell.mk .bf16 (value16 (uniformWeight candidate))

def expectedAfter (candidate : Bool) (slot : Nat) :=
  if slot=0 then zero16 else uniformWeight candidate

theorem exact_weighted (candidate : Bool) (slot : Nat) :
    FP.add .ieeeValue (expectedAfter candidate slot)
      (FP.mul .ieeeValue (uniformWeight candidate) (if slot=0 then one16 else zero16))=
      uniformWeight candidate := by
  by_cases h : slot=0 <;> cases candidate <;>
    simp only [expectedAfter,h,if_true,if_false] <;> decide +kernel

theorem output_lane (rest : Algebra Carrier) (candidate : Bool) (token slot : Nat)
    (s : State Carrier) (sample : Payload s.mem)
    (p : s.mem "route_prob" (token*6+slot)=Cell.mk .bf16 (value16 (uniformWeight candidate)))
    (previous : s.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedAfter candidate slot))) :
    outputAfter (sigmoidRest rest) s.mem token slot slot (0,0,PUnit.unit)=value16 (uniformWeight candidate) := by
  have idCast (a : Carrier) : (model rest).cast none .bf16 .bf16 a=a := rfl
  have mul (a b : FP.Value .bf16) :
      (model rest).binary p32 .bf16 .mul (value16 a) (value16 b)=value16 (FP.mul .ieeeValue a b) := rfl
  have add (a b : FP.Value .bf16) :
      (model rest).binary p32 .bf16 .add (value16 a) (value16 b)=value16 (FP.add .ieeeValue a b) := rfl
  have offset : token*2048+(0:Fin 2048).val=token*2048 := by rw [show (0:Fin 2048).val=0 by rfl,Nat.add_zero]
  unfold outputAfter
  simp only [offset,p,previous,read_word,payload_expert_word rest s.mem sample,idCast,mul,add,exact_weighted]

theorem expert_step (rest : Algebra Carrier) (candidate : Bool) (bounds : RegionName → Nat) (valid : Bounds bounds)
    (token slot : Nat) (tokenInside : token<16) (slotInside : slot<6) (s : State Carrier)
    (ready : DispatchReady candidate s) (tokenReg : s.regs .nat [] "token"=some (fun _=>token))
    (previous : s.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedAfter candidate slot))) :
    ∃ t, run (model rest) expertCode (s.setReg "slot" .nat [] (fun _=>slot))=some t ∧
      Safety.traceSafeList (model rest) bounds expertCode (s.setReg "slot" .nat [] (fun _=>slot)) ∧
      DispatchReady candidate t ∧ t.regs .nat [] "token"=some (fun _=>token) ∧
      t.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedAfter candidate (slot+1))) ∧
      ∀ (r : RegionName) i, (r≠"out" ∨ ∀ j : Fin 2048, i≠token*2048+j.val) → t.mem r i=s.mem r i := by
  let tk : Fin 16 := ⟨token,tokenInside⟩
  let sc : Fin 6 := ⟨slot,slotInside⟩
  let readyInput : Dispatch s token slot := ⟨tokenReg,ready.shared.axes,ready.routed.index tk slot slotInside⟩
  let first := expertLoad (sigmoidRest rest) token slot s readyInput
  let loaded := loaded_registers (sigmoidRest rest) token slot s readyInput
  let mid := activateExperts (sigmoidRest rest) token slot first.val loaded
  let active := activated_registers (sigmoidRest rest) token slot first.val loaded
  let last := finishExpert (sigmoidRest rest) token slot mid.val active
  have same : mid.val.mem=s.mem := (activation_memory (sigmoidRest rest) token slot first.val loaded).trans
    (load_memory (sigmoidRest rest) token slot s readyInput)
  have frame (r : RegionName) (i : Nat) (out : r≠"out" ∨ ∀ j : Fin 2048, i≠token*2048+j.val) :
      last.val.mem r i=s.mem r i :=
    (finish_frame (sigmoidRest rest) token slot mid.val active r i out).trans (congrFun (congrFun same r) i)
  have sample : Payload mid.val.mem := by rw [same]; exact ready.sample
  have probability : mid.val.mem "route_prob" (token*6+slot)=Cell.mk .bf16 (value16 (uniformWeight candidate)) := by
    rw [same]
    exact ready.probability tk sc
  have old : mid.val.mem "out" (token*2048)=Cell.mk .bf16 (value16 (expectedAfter candidate slot)) := by
    rw [same]
    exact previous
  have saved := finish_written (sigmoidRest rest) token slot mid.val active (0:Fin 2048)
  simp only [show (0:Fin 2048).val=0 by rfl,Nat.add_zero] at saved
  have result := saved.trans (congrArg (Cell.mk .bf16) (output_lane rest candidate token slot mid.val sample probability old))
  have sameX : last.val.regs .bf16 [16,2048] "x"=s.regs .bf16 [16,2048] "x" :=
    (preserve_x_finish (sigmoidRest rest) token slot mid.val active).trans
      ((preserve_x_activate (sigmoidRest rest) token slot first.val loaded).trans (preserve_x_load (sigmoidRest rest) token slot s readyInput))
  have xMemory : xValues last.val.mem=xValues s.mem := by
    funext j
    unfold xValues
    rw [frame "x" _ (Or.inl (by decide))]
  have surviving : DispatchReady candidate last.val := by
    constructor
    · exact ⟨finish_axes (sigmoidRest rest) token slot mid.val active,sameX.trans (ready.shared.input.trans (congrArg some xMemory.symm))⟩
    · exact preserve_payload s.mem last.val.mem ready.sample (fun r i h _ _ _=>frame r i (Or.inl h))
    · constructor
      · intro i j h
        rw [frame "route_index" _ (Or.inl (by decide))]
        exact ready.routed.index i j h
      · intro i j h
        rw [frame "route_score" _ (Or.inl (by decide))]
        exact ready.routed.score i j h
    · intro i j
      rw [frame "route_prob" _ (Or.inl (by decide))]
      exact ready.probability i j
  refine ⟨last.val,?_,?_,surviving,finish_token (sigmoidRest rest) token slot mid.val active,?_,frame⟩
  · rw [expert_split]
    exact append_run _ _ _ _ _ _ first.property (append_run _ _ _ _ _ _ mid.property last.property)
  · rw [expert_split]
    refine append_safe _ _ _ _ _ _ first.property (expert_load_safe (sigmoidRest rest) token slot tokenInside slotInside bounds
      valid.index valid.probability valid.token valid.gate valid.up s readyInput) ?_
    exact append_safe _ _ _ _ _ _ mid.property (expert_activation_safe (sigmoidRest rest) token slot bounds first.val loaded)
      (expert_finish_safe (sigmoidRest rest) token slot tokenInside slotInside bounds valid.down valid.output mid.val active)
  · have nonzero : slot+1≠0 := Nat.succ_ne_zero slot
    simpa only [expectedAfter,nonzero,if_false] using result

#axiomsClean exact_weighted
#axiomsClean expert_step
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
