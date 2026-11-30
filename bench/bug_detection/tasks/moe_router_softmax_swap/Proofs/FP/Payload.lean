import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.RouteLoop

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero16 zero32)
open VeriTile.Triton.FP.MoETopKRenorm
  (SampleMemory preserve_sample expertValue expertActivation tokenInput gateInput downInput
    sharedDelta sharedActivation sharedDown sharedGate xValues)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7600000

/-- Neither the expert nor the shared MLP reads the router buffer after selection. -/
def withoutRouter (mem : RegionName→Nat→Cell Carrier) : RegionName→Nat→Cell Carrier :=
  fun r i=>if r="router" then Cell.mk .real (value32 zero32) else mem r i

abbrev Payload (mem : RegionName→Nat→Cell Carrier) : Prop := SampleMemory (withoutRouter mem)

theorem preserve_payload (a b : RegionName→Nat→Cell Carrier) (source : Payload a)
    (frame : ∀ (r : RegionName) i, r≠"out" → r≠"route_index" → r≠"route_score" → r≠"route_prob" → b r i=a r i) :
    Payload b := by
  apply preserve_sample _ _ source
  intro r i out index score prob
  by_cases router : r="router" <;>
    simp only [withoutRouter,router,if_true,if_false,frame r i out index score prob]

theorem payload_expert_word (rest : Algebra Carrier) (mem : RegionName→Nat→Cell Carrier)
    (sample : Payload mem) (token slot : Nat) :
    expertValue (sigmoidRest rest) mem token slot (0,0,PUnit.unit) =
      value16 (if slot=0 then VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph.one16 else zero16) := by
  have frame : expertValue (sigmoidRest rest) (withoutRouter mem) token slot =
      expertValue (sigmoidRest rest) mem token slot := by
    have input : tokenInput (withoutRouter mem) token = tokenInput mem token := rfl
    have gate : gateInput (withoutRouter mem) "gate" slot = gateInput mem "gate" slot := rfl
    have up : gateInput (withoutRouter mem) "up" slot = gateInput mem "up" slot := rfl
    have down : downInput (withoutRouter mem) slot = downInput mem slot := rfl
    simp only [expertValue,expertActivation,input,gate,up,down]
  rw [←frame]
  exact VeriTile.Triton.FP.MoETopKRenorm.expert_word (sigmoidRest rest) (withoutRouter mem) sample token slot

theorem payload_shared_zero (rest : Algebra Carrier) (mem : RegionName→Nat→Cell Carrier)
    (sample : Payload mem) :
    sharedDelta (sigmoidRest rest) mem (0,0,PUnit.unit)=value16 zero16 := by
  have frame : sharedDelta (sigmoidRest rest) (withoutRouter mem)=sharedDelta (sigmoidRest rest) mem := by
    have input : xValues (withoutRouter mem) = xValues mem := rfl
    have gate : sharedGate (withoutRouter mem) "shared_gate" = sharedGate mem "shared_gate" := rfl
    have up : sharedGate (withoutRouter mem) "shared_up" = sharedGate mem "shared_up" := rfl
    have down : sharedDown (withoutRouter mem) = sharedDown mem := rfl
    simp only [sharedDelta,sharedActivation,input,gate,up,down]
  rw [←frame]
  exact VeriTile.Triton.FP.MoETopKRenorm.no_shared_delta (sigmoidRest rest) (withoutRouter mem) sample

#axiomsClean payload_expert_word
#axiomsClean payload_shared_zero
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
