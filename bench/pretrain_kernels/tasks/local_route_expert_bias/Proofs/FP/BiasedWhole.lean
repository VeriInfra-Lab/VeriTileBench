import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedComplete

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

theorem biased_route {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (b : RegionName→Nat) (s t : State α)
    (lb : Bounds Bool.true (biasedScratch Bool.false) b)
    (rb : Bounds Bool.true (biasedScratch Bool.true) b)
    (input : Agree 32768 s t "input0" "input0") :
    let d := biasedScratch Bool.false
    let e := biasedScratch Bool.true
    ∃ u v, Trace (model rest eq lt) b (biasedBody d) s u ∧
      Trace (model rest eq lt) b (biasedBody e) t v ∧
      Frames (biasedCompleteWritten.map (Slot.window d)) s u ∧
      Frames (biasedCompleteWritten.map (Slot.window e)) t v ∧ Agree 32768 u v "out" "out" := by
  let d := biasedScratch Bool.false
  let e := biasedScratch Bool.true
  have dn := biased_regions Bool.false
  have en := biased_regions Bool.true
  obtain ⟨prepared⟩ := biasedPrepare_executes rest eq lt d e b lb rb dn en s t input
  obtain ⟨selected⟩ := biasedSelect_executes rest eq lt d e b lb rb dn en s t prepared
  obtain ⟨finished⟩ := biasedComplete_executes rest eq lt d e b lb rb dn en s t selected
  refine ⟨finished.left,finished.right,?_,?_,finished.leftFrame,finished.rightFrame,
    finished.knownEqual .out (by decide)⟩
  · simpa only [biasedCompleteCode,biasedSelectCode,biasedPrepareCode,biasedBody,List.append_assoc] using finished.leftTrace
  · simpa only [biasedCompleteCode,biasedSelectCode,biasedPrepareCode,biasedBody,List.append_assoc] using finished.rightTrace

#axiomsClean biased_route

end
end VeriTile.Triton.FP.RouterScratch
