import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainGuardedTotalMap
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateGuardedTotalMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000



theorem fusedGuardedTotal_memory {α : Type} [Inhabited α] (rows : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (r : RegionName) (i : Nat) :
    (fusedGuardedTotalRun rows rest eq lt d s).val.mem r i =
      (plainGuardedTotalRun rows rest eq lt d s).val.mem r i := by
  by_cases outside : r ≠ d.guardedTotal ∨ rows ≤ i
  · rw [fusedGuardedTotal_frame rows rest eq lt d s r i outside,
      plainGuardedTotal_frame rows rest eq lt d s r i outside]
  · simp only [not_or,not_not,not_le] at outside
    rcases outside with ⟨rfl, inside⟩
    simp only [fusedGuardedTotalRun,plainGuardedTotalRun]
    rw [dense_at rows d.guardedTotal _ _ i inside, dense_at rows d.guardedTotal _ _ i inside]

attribute [local irreducible] plainGuardedTotalRun fusedGuardedTotalRun in
theorem mixedGuardedTotal_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 256 s t d.total e.total)
    : Nonempty (SharedWrite (model rest eq lt) b (plainGuardedTotal d).surfaceBody (fusedGuardedTotal e).surfaceBody
      d.guardedTotal e.guardedTotal 256 s t) := by
  simp only [plainGuardedTotal_source,fusedGuardedTotal_source]
  let first := plainGuardedTotalRun 256 rest eq lt d s
  let second := fusedGuardedTotalRun 256 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainGuardedTotal_safe 256 (by decide) rest eq lt d s b (lb .guardedTotal (by decide)) (lb .total (by decide))⟩,
    ⟨second.property,fusedGuardedTotal_safe 256 (by decide) rest eq lt e t b (rb .guardedTotal (by decide)) (rb .total (by decide))⟩,
    ?_,?_,?_⟩⟩
  · intro q i outside
    exact plainGuardedTotal_frame 256 rest eq lt d s q i (outside (d.guardedTotal,256) (by simp))
  · intro q i outside
    exact fusedGuardedTotal_frame 256 rest eq lt e t q i (outside (e.guardedTotal,256) (by simp))
  · intro lane
    have shared := plainGuardedTotal_agree 256 (by decide) rest eq lt d e s t word0 lane
    exact shared.trans (fusedGuardedTotal_memory 256 rest eq lt e t e.guardedTotal lane.val).symm

#axiomsClean mixedGuardedTotal_pair

end
end VeriTile.Triton.FP.RouterScratch
