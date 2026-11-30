import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedTotal
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedTotalRun

theorem biasedTotal_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.gathered e.gathered)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedTotal d).surfaceBody (biasedTotal e).surfaceBody
      d.total e.total 256 s t) := by
  simp only [biasedTotal_source]
  let M := model rest eq lt
  let first := biasedTotalRun 256 M d s
  let second := biasedTotalRun 256 M e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedTotal_safe 256 (by decide) M d s b (lb .gathered (by decide)) (lb .total (by decide))⟩,
    ⟨second.property,biasedTotal_safe 256 (by decide) M e t b (rb .gathered (by decide)) (rb .total (by decide))⟩,
    ?_,?_,biasedTotal_agree 256 (by decide) M d e s t word0⟩⟩
  · intro q i outside
    exact biasedTotal_frame 256 M d s q i (outside (d.total,256) (by simp))
  · intro q i outside
    exact biasedTotal_frame 256 M e t q i (outside (e.total,256) (by simp))

#axiomsClean biasedTotal_pair

end
end VeriTile.Triton.FP.RouterScratch
