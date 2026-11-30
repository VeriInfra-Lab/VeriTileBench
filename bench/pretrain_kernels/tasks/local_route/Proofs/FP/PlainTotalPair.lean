import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainTotal
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainTotalRun

theorem plainTotal_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.gathered e.gathered)
    : Nonempty (SharedWrite (model rest eq lt) b (plainTotal d).surfaceBody (plainTotal e).surfaceBody
      d.total e.total 256 s t) := by
  simp only [plainTotal_source]
  let M := model rest eq lt
  let first := plainTotalRun 256 M d s
  let second := plainTotalRun 256 M e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainTotal_safe 256 (by decide) M d s b (lb .gathered (by decide)) (lb .total (by decide))⟩,
    ⟨second.property,plainTotal_safe 256 (by decide) M e t b (rb .gathered (by decide)) (rb .total (by decide))⟩,
    ?_,?_,plainTotal_agree 256 (by decide) M d e s t word0⟩⟩
  · intro q i outside
    exact plainTotal_frame 256 M d s q i (outside (d.total,256) (by simp))
  · intro q i outside
    exact plainTotal_frame 256 M e t q i (outside (e.total,256) (by simp))

#axiomsClean plainTotal_pair

end
end VeriTile.Triton.FP.RouterScratch
