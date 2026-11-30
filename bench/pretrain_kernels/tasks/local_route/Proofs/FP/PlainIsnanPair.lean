import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIsnanMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainIsnanRun

theorem plainIsnan_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.sigmoid e.sigmoid)
    : Nonempty (SharedWrite (model rest eq lt) b (plainIsnan d).surfaceBody (plainIsnan e).surfaceBody
      d.isnan e.isnan 32768 s t) := by
  simp only [plainIsnan_source]
  let first := plainIsnanRun 32768 rest eq lt d s
  let second := plainIsnanRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainIsnan_safe 32768 (by decide) rest eq lt d s b (lb .isnan (by decide)) (lb .sigmoid (by decide))⟩,
    ⟨second.property,plainIsnan_safe 32768 (by decide) rest eq lt e t b (rb .isnan (by decide)) (rb .sigmoid (by decide))⟩,
    ?_,?_,plainIsnan_agree 32768 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact plainIsnan_frame 32768 rest eq lt d s q i (outside (d.isnan,32768) (by simp))
  · intro q i outside
    exact plainIsnan_frame 32768 rest eq lt e t q i (outside (e.isnan,32768) (by simp))

#axiomsClean plainIsnan_pair

end
end VeriTile.Triton.FP.RouterScratch
