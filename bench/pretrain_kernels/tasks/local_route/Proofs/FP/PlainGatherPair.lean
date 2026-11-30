import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainGather
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainGatherRun

theorem plainGather_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.sigmoid e.sigmoid)
    (word1 : Agree 32768 s t d.sortedIndex e.sortedIndex)
    : Nonempty (SharedWrite (model rest eq lt) b (plainGathered d).surfaceBody (plainGathered e).surfaceBody
      d.gathered e.gathered 1536 s t) := by
  simp only [plainGathered_source]
  let M := model rest eq lt
  let first := plainGatherRun 1536 M d s
  let second := plainGatherRun 1536 M e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainGather_safe 1536 M d s b (lb .sigmoid (by decide)) (lb .sortedIndex (by decide)) (lb .gathered (by decide))⟩,
    ⟨second.property,plainGather_safe 1536 M e t b (rb .sigmoid (by decide)) (rb .sortedIndex (by decide)) (rb .gathered (by decide))⟩,
    ?_,?_,plainGather_agree 1536 M d e s t (load_identity rest eq lt) word0 word1⟩⟩
  · intro q i outside
    exact plainGather_frame 1536 M d s q i (outside (d.gathered,1536) (by simp))
  · intro q i outside
    exact plainGather_frame 1536 M e t q i (outside (e.gathered,1536) (by simp))

#axiomsClean plainGather_pair

end
end VeriTile.Triton.FP.RouterScratch
