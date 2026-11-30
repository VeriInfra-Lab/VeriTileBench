import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedGuardedTotalMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedGuardedTotalRun

theorem biasedGuardedTotal_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 256 s t d.total e.total)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedGuardedTotal d).surfaceBody (biasedGuardedTotal e).surfaceBody
      d.guardedTotal e.guardedTotal 256 s t) := by
  simp only [biasedGuardedTotal_source]
  let first := biasedGuardedTotalRun 256 rest eq lt d s
  let second := biasedGuardedTotalRun 256 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedGuardedTotal_safe 256 (by decide) rest eq lt d s b (lb .guardedTotal (by decide)) (lb .total (by decide))⟩,
    ⟨second.property,biasedGuardedTotal_safe 256 (by decide) rest eq lt e t b (rb .guardedTotal (by decide)) (rb .total (by decide))⟩,
    ?_,?_,biasedGuardedTotal_agree 256 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact biasedGuardedTotal_frame 256 rest eq lt d s q i (outside (d.guardedTotal,256) (by simp))
  · intro q i outside
    exact biasedGuardedTotal_frame 256 rest eq lt e t q i (outside (e.guardedTotal,256) (by simp))

#axiomsClean biasedGuardedTotal_pair

end
end VeriTile.Triton.FP.RouterScratch
