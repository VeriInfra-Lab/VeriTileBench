import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainTotal
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateTotal
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000



theorem fusedTotal_memory {α : Type} [Inhabited α] (rows : Nat) (M : Algebra α)
    (d : Scratch) (s : State α) (r : RegionName) (i : Nat) :
    (fusedTotalRun rows M d s).val.mem r i =
      (plainTotalRun rows M d s).val.mem r i := by
  by_cases outside : r ≠ d.total ∨ rows ≤ i
  · rw [fusedTotal_frame rows M d s r i outside, plainTotal_frame rows M d s r i outside]
  · simp only [not_or,not_not,not_le] at outside
    rcases outside with ⟨rfl, inside⟩
    simp only [fusedTotalRun,plainTotalRun]
    rw [dense_at rows d.total _ _ i inside, dense_at rows d.total _ _ i inside]

attribute [local irreducible] plainTotalRun fusedTotalRun in
theorem mixedTotal_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.gathered e.gathered)
    : Nonempty (SharedWrite (model rest eq lt) b (plainTotal d).surfaceBody (fusedTotal e).surfaceBody
      d.total e.total 256 s t) := by
  simp only [plainTotal_source,fusedTotal_source]
  let M := model rest eq lt
  let first := plainTotalRun 256 M d s
  let second := fusedTotalRun 256 M e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainTotal_safe 256 (by decide) M d s b (lb .gathered (by decide)) (lb .total (by decide))⟩,
    ⟨second.property,fusedTotal_safe 256 (by decide) M e t b (rb .gathered (by decide)) (rb .total (by decide))⟩,
    ?_,?_,?_⟩⟩
  · intro q i outside
    exact plainTotal_frame 256 M d s q i (outside (d.total,256) (by simp))
  · intro q i outside
    exact fusedTotal_frame 256 M e t q i (outside (e.total,256) (by simp))
  · intro lane
    have shared := plainTotal_agree 256 (by decide) M d e s t word0 lane
    exact shared.trans (fusedTotal_memory 256 M e t e.total lane.val).symm

#axiomsClean mixedTotal_pair

end
end VeriTile.Triton.FP.RouterScratch
