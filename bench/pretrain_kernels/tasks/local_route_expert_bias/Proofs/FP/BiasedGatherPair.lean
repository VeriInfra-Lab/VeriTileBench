import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedGather
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedGatherRun

theorem biasedGather_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.sigmoid e.sigmoid)
    (word1 : Agree 32768 s t d.sortedIndex e.sortedIndex)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedGathered d).surfaceBody (biasedGathered e).surfaceBody
      d.gathered e.gathered 1536 s t) := by
  simp only [biasedGathered_source]
  let M := model rest eq lt
  let first := biasedGatherRun 1536 M d s
  let second := biasedGatherRun 1536 M e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedGather_safe 1536 M d s b (lb .sigmoid (by decide)) (lb .sortedIndex (by decide)) (lb .gathered (by decide))⟩,
    ⟨second.property,biasedGather_safe 1536 M e t b (rb .sigmoid (by decide)) (rb .sortedIndex (by decide)) (rb .gathered (by decide))⟩,
    ?_,?_,biasedGather_agree 1536 M d e s t (load_identity rest eq lt) word0 word1⟩⟩
  · intro q i outside
    exact biasedGather_frame 1536 M d s q i (outside (d.gathered,1536) (by simp))
  · intro q i outside
    exact biasedGather_frame 1536 M e t q i (outside (e.gathered,1536) (by simp))

#axiomsClean biasedGather_pair

end
end VeriTile.Triton.FP.RouterScratch
