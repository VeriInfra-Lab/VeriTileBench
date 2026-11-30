import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainComplete

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

theorem plain_route {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (b : RegionName→Nat) (s t : State α)
    (lb : Bounds Bool.false (plainScratch Bool.false) b)
    (rb : Bounds Bool.false (plainScratch Bool.true) b)
    (input : Agree 32768 s t "input0" "input0") :
    let d := plainScratch Bool.false
    let e := plainScratch Bool.true
    ∃ u v, Trace (model rest eq lt) b (plainBody d) s u ∧
      Trace (model rest eq lt) b (plainBody e) t v ∧
      Frames (plainCompleteWritten.map (Slot.window d)) s u ∧
      Frames (plainCompleteWritten.map (Slot.window e)) t v ∧ Agree 32768 u v "out" "out" := by
  let d := plainScratch Bool.false
  let e := plainScratch Bool.true
  have dn := plain_regions Bool.false
  have en := plain_regions Bool.true
  obtain ⟨prepared⟩ := plainPrepare_executes rest eq lt d e b lb rb dn en s t input
  obtain ⟨selected⟩ := plainSelect_executes rest eq lt d e b lb rb dn en s t prepared
  obtain ⟨finished⟩ := plainComplete_executes rest eq lt d e b lb rb dn en s t selected
  refine ⟨finished.left,finished.right,?_,?_,finished.leftFrame,finished.rightFrame,
    finished.knownEqual .out (by decide)⟩
  · simpa only [plainCompleteCode,plainSelectCode,plainPrepareCode,plainBody,List.append_assoc] using finished.leftTrace
  · simpa only [plainCompleteCode,plainSelectCode,plainPrepareCode,plainBody,List.append_assoc] using finished.rightTrace

#axiomsClean plain_route

end
end VeriTile.Triton.FP.RouterScratch
