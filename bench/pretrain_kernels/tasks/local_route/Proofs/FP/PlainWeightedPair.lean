import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainWeightedMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainWeightedRun

theorem plainWeighted_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.normalized e.normalized)
    : Nonempty (SharedWrite (model rest eq lt) b (plainWeighted d).surfaceBody (plainWeighted e).surfaceBody
      d.weighted e.weighted 1536 s t) := by
  simp only [plainWeighted_source]
  let first := plainWeightedRun 1536 rest eq lt d s
  let second := plainWeightedRun 1536 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainWeighted_safe 1536 (by decide) rest eq lt d s b (lb .weighted (by decide)) (lb .normalized (by decide))⟩,
    ⟨second.property,plainWeighted_safe 1536 (by decide) rest eq lt e t b (rb .weighted (by decide)) (rb .normalized (by decide))⟩,
    ?_,?_,plainWeighted_agree 1536 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact plainWeighted_frame 1536 rest eq lt d s q i (outside (d.weighted,1536) (by simp))
  · intro q i outside
    exact plainWeighted_frame 1536 rest eq lt e t q i (outside (e.weighted,1536) (by simp))

#axiomsClean plainWeighted_pair

end
end VeriTile.Triton.FP.RouterScratch
