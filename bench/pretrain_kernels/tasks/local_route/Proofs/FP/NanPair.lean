import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Nan
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainNanRun

theorem plainNan_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : 1≤b d.nan)
    (rb : 1≤b e.nan)
    (s t : State α)
    : Nonempty (SharedWrite (model rest eq lt) b (plainNan d).surfaceBody (plainNan e).surfaceBody
      d.nan e.nan 1 s t) := by
  let M := model rest eq lt
  let first := plainNanRun M d s
  let second := plainNanRun M e t
  refine ⟨⟨first.val,second.val,⟨first.property,plainNan_safe M d s b lb⟩,
    ⟨second.property,plainNan_safe M e t b rb⟩,?_,?_,plainNan_agree M d e s t⟩⟩
  · intro q i outside
    exact plainNan_frame M d s q i (outside (d.nan,1) (by simp))
  · intro q i outside
    exact plainNan_frame M e t q i (outside (e.nan,1) (by simp))

theorem biasedNan_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : 1≤b d.nan)
    (rb : 1≤b e.nan)
    (s t : State α)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedNan d).surfaceBody (biasedNan e).surfaceBody
      d.nan e.nan 1 s t) := by
  simp only [biased_nan_source]
  exact plainNan_pair rest eq lt d e b lb rb s t

#axiomsClean plainNan_pair
#axiomsClean biasedNan_pair

end
end VeriTile.Triton.FP.RouterScratch
