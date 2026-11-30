import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedExpertBiasMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedExpertBiasRun

theorem biasedExpertBias_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.sigmoid e.sigmoid)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedExpertBias d).surfaceBody (biasedExpertBias e).surfaceBody
      d.expertBias e.expertBias 32768 s t) := by
  simp only [biasedExpertBias_source]
  let first := biasedExpertBiasRun 32768 rest eq lt d s
  let second := biasedExpertBiasRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedExpertBias_safe 32768 (by decide) rest eq lt d s b (lb .expertBias (by decide)) (lb .sigmoid (by decide))⟩,
    ⟨second.property,biasedExpertBias_safe 32768 (by decide) rest eq lt e t b (rb .expertBias (by decide)) (rb .sigmoid (by decide))⟩,
    ?_,?_,biasedExpertBias_agree 32768 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact biasedExpertBias_frame 32768 rest eq lt d s q i (outside (d.expertBias,32768) (by simp))
  · intro q i outside
    exact biasedExpertBias_frame 32768 rest eq lt e t q i (outside (e.expertBias,32768) (by simp))

#axiomsClean biasedExpertBias_pair

end
end VeriTile.Triton.FP.RouterScratch
