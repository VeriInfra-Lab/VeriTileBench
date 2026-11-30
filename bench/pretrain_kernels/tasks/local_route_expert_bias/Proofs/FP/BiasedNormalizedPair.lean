import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedNormalizedMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedNormalizedRun

theorem biasedNormalized_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.gathered e.gathered)
    (word1 : Agree 256 s t d.guardedTotal e.guardedTotal)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedNormalized d).surfaceBody (biasedNormalized e).surfaceBody
      d.normalized e.normalized 1536 s t) := by
  simp only [biasedNormalized_source]
  let first := biasedNormalizedRun 1536 rest eq lt d s
  let second := biasedNormalizedRun 1536 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedNormalized_safe 1536 (by decide) rest eq lt d s b (lb .normalized (by decide)) (lb .gathered (by decide)) (lb .guardedTotal (by decide))⟩,
    ⟨second.property,biasedNormalized_safe 1536 (by decide) rest eq lt e t b (rb .normalized (by decide)) (rb .gathered (by decide)) (rb .guardedTotal (by decide))⟩,
    ?_,?_,biasedNormalized_agree 1536 (by decide) rest eq lt d e s t word0 word1⟩⟩
  · intro q i outside
    exact biasedNormalized_frame 1536 rest eq lt d s q i (outside (d.normalized,1536) (by simp))
  · intro q i outside
    exact biasedNormalized_frame 1536 rest eq lt e t q i (outside (e.normalized,1536) (by simp))

#axiomsClean biasedNormalized_pair

end
end VeriTile.Triton.FP.RouterScratch
