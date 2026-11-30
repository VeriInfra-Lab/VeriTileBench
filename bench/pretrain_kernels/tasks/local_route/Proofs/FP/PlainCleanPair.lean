import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainCleanMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainCleanRun

theorem plainClean_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.isnan e.isnan)
    (word1 : Agree 1 s t d.nan e.nan)
    (word2 : Agree 32768 s t d.sigmoid e.sigmoid)
    : Nonempty (SharedWrite (model rest eq lt) b (plainClean d).surfaceBody (plainClean e).surfaceBody
      d.clean e.clean 32768 s t) := by
  simp only [plainClean_source]
  let first := plainCleanRun 32768 rest eq lt d s
  let second := plainCleanRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainClean_safe 32768 (by decide) rest eq lt d s b (lb .clean (by decide)) (lb .isnan (by decide)) (lb .nan (by decide)) (lb .sigmoid (by decide))⟩,
    ⟨second.property,plainClean_safe 32768 (by decide) rest eq lt e t b (rb .clean (by decide)) (rb .isnan (by decide)) (rb .nan (by decide)) (rb .sigmoid (by decide))⟩,
    ?_,?_,plainClean_agree 32768 (by decide) rest eq lt d e s t word0 word1 word2⟩⟩
  · intro q i outside
    exact plainClean_frame 32768 rest eq lt d s q i (outside (d.clean,32768) (by simp))
  · intro q i outside
    exact plainClean_frame 32768 rest eq lt e t q i (outside (e.clean,32768) (by simp))

#axiomsClean plainClean_pair

end
end VeriTile.Triton.FP.RouterScratch
