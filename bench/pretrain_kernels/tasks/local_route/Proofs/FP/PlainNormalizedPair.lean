import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainNormalizedMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainNormalizedRun

theorem plainNormalized_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.gathered e.gathered)
    (word1 : Agree 256 s t d.guardedTotal e.guardedTotal)
    : Nonempty (SharedWrite (model rest eq lt) b (plainNormalized d).surfaceBody (plainNormalized e).surfaceBody
      d.normalized e.normalized 1536 s t) := by
  simp only [plainNormalized_source]
  let first := plainNormalizedRun 1536 rest eq lt d s
  let second := plainNormalizedRun 1536 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainNormalized_safe 1536 (by decide) rest eq lt d s b (lb .normalized (by decide)) (lb .gathered (by decide)) (lb .guardedTotal (by decide))⟩,
    ⟨second.property,plainNormalized_safe 1536 (by decide) rest eq lt e t b (rb .normalized (by decide)) (rb .gathered (by decide)) (rb .guardedTotal (by decide))⟩,
    ?_,?_,plainNormalized_agree 1536 (by decide) rest eq lt d e s t word0 word1⟩⟩
  · intro q i outside
    exact plainNormalized_frame 1536 rest eq lt d s q i (outside (d.normalized,1536) (by simp))
  · intro q i outside
    exact plainNormalized_frame 1536 rest eq lt e t q i (outside (e.normalized,1536) (by simp))

#axiomsClean plainNormalized_pair

end
end VeriTile.Triton.FP.RouterScratch
