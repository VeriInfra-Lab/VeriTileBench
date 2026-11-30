import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedIsnanMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedIsnanRun

theorem biasedIsnan_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.expertBias e.expertBias)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedIsnan d).surfaceBody (biasedIsnan e).surfaceBody
      d.isnan e.isnan 32768 s t) := by
  simp only [biasedIsnan_source]
  let first := biasedIsnanRun 32768 rest eq lt d s
  let second := biasedIsnanRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedIsnan_safe 32768 (by decide) rest eq lt d s b (lb .isnan (by decide)) (lb .expertBias (by decide))⟩,
    ⟨second.property,biasedIsnan_safe 32768 (by decide) rest eq lt e t b (rb .isnan (by decide)) (rb .expertBias (by decide))⟩,
    ?_,?_,biasedIsnan_agree 32768 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact biasedIsnan_frame 32768 rest eq lt d s q i (outside (d.isnan,32768) (by simp))
  · intro q i outside
    exact biasedIsnan_frame 32768 rest eq lt e t q i (outside (e.isnan,32768) (by simp))

#axiomsClean biasedIsnan_pair

end
end VeriTile.Triton.FP.RouterScratch
