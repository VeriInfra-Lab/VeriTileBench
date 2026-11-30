import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Loops
import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.SharedOutput
import bench.bug_detection.tasks.moe_probs_on_input.Proofs.FP.Prefix

namespace VeriTile.Triton.FP.MoEProbabilitiesOnInput
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.MoETopKRenorm (cleared Bounds SampleMemory
  sharedStage shared_safe SharedReady shared_read sharedValue no_shared_delta
  p32 append_run append_safe)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

theorem preserves (rest : Algebra Carrier) (s : State Carrier) (ready : SharedReady s) (sample : SampleMemory s.mem)
    (prev : s.mem "out" 0=Cell.mk .bf16 (value16 candidateWord)) :
    (sharedStage (extra rest) s ready).val.mem "out" 0=Cell.mk .bf16 (value16 candidateWord) := by
  rw [shared_read]
  unfold sharedValue
  have loc : (0 : Fin 16).val*2048+(0 : Fin 2048).val=0 := by
    rw [show (0:Fin 16).val=0 by rfl,show (0:Fin 2048).val=0 by rfl]
  have idc (a : Carrier) : (profile rest).cast none .bf16 .bf16 a=a := rfl
  have add (a b : FP.Value .bf16) :
      (profile rest).binary p32 .bf16 .add (value16 a) (value16 b)=value16 (FP.add .ieeeValue a b) := rfl
  have result : FP.add .ieeeValue candidateWord zero16=candidateWord := by decide +kernel
  have zero := no_shared_delta (extra rest) s.mem sample
  simp only [loc,prev,MoETopKRenorm.read_word,zero,idc,add,result]

attribute [local irreducible] sharedStage in
theorem suffix (rest : Algebra Carrier) (b : RegionName → Nat) (valid : Bounds b)
    (s : State Carrier) (ready : MoETopKRenorm.DispatchReady Bool.false s)
    (clear : ∀ j : Fin 16, cleared s.mem j) :
    ∃ t, run (profile rest) ([candidateExperts]++MoETopKRenorm.sharedCode) s=some t ∧
      Safety.traceSafeList (profile rest) b ([candidateExperts]++MoETopKRenorm.sharedCode) s ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 candidateWord) := by
  obtain ⟨experts,expertRun,expertSafe,expertRegs,expertWord⟩ := run_experts rest b valid s ready clear
  let shared := sharedStage (extra rest) experts expertRegs.shared
  refine ⟨shared.val,?_,?_,
    preserves rest experts expertRegs.shared expertRegs.sample expertWord⟩
  · exact append_run _ _ _ _ _ _ expertRun shared.property
  · exact append_safe _ _ _ _ _ _ expertRun expertSafe
      (shared_safe (extra rest) b experts expertRegs.shared valid.sharedGate valid.sharedUp valid.sharedDown valid.output)

theorem candidate_run (rest : Algebra Carrier) (b : RegionName → Nat) (valid : Bounds b)
    (s : State Carrier) (sample : SampleMemory s.mem) :
    ∃ t, run (profile rest) candidateCode s=some t ∧
      Safety.traceSafeList (profile rest) b candidateCode s ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 candidateWord) := by
  obtain ⟨seeded,before,prefixSafe,ready,clear⟩ := prefix_ready (extra rest) b valid s sample
  obtain ⟨t,tail,tailSafe,word⟩ := suffix rest b valid seeded ready clear
  rw [candidate_split]
  exact ⟨t,append_run _ _ _ _ _ _ before tail,append_safe _ _ _ _ _ _ before prefixSafe tailSafe,word⟩

#axiomsClean candidate_run
end
end VeriTile.Triton.FP.MoEProbabilitiesOnInput
