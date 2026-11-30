import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainWeightedMap
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateWeightedMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000



theorem fusedWeighted_memory {α : Type} [Inhabited α] (rows : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (r : RegionName) (i : Nat) :
    (fusedWeightedRun rows rest eq lt d s).val.mem r i =
      (plainWeightedRun rows rest eq lt d s).val.mem r i := by
  by_cases outside : r ≠ d.weighted ∨ rows ≤ i
  · rw [fusedWeighted_frame rows rest eq lt d s r i outside,
      plainWeighted_frame rows rest eq lt d s r i outside]
  · simp only [not_or,not_not,not_le] at outside
    rcases outside with ⟨rfl, inside⟩
    simp only [fusedWeightedRun,plainWeightedRun]
    rw [dense_at rows d.weighted _ _ i inside, dense_at rows d.weighted _ _ i inside]

attribute [local irreducible] plainWeightedRun fusedWeightedRun in
theorem mixedWeighted_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 1536 s t d.normalized e.normalized)
    : Nonempty (SharedWrite (model rest eq lt) b (plainWeighted d).surfaceBody (fusedWeighted e).surfaceBody
      d.weighted e.weighted 1536 s t) := by
  simp only [plainWeighted_source,fusedWeighted_source]
  let first := plainWeightedRun 1536 rest eq lt d s
  let second := fusedWeightedRun 1536 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainWeighted_safe 1536 (by decide) rest eq lt d s b (lb .weighted (by decide)) (lb .normalized (by decide))⟩,
    ⟨second.property,fusedWeighted_safe 1536 (by decide) rest eq lt e t b (rb .weighted (by decide)) (rb .normalized (by decide))⟩,
    ?_,?_,?_⟩⟩
  · intro q i outside
    exact plainWeighted_frame 1536 rest eq lt d s q i (outside (d.weighted,1536) (by simp))
  · intro q i outside
    exact fusedWeighted_frame 1536 rest eq lt e t q i (outside (e.weighted,1536) (by simp))
  · intro lane
    have shared := plainWeighted_agree 1536 (by decide) rest eq lt d e s t word0 lane
    exact shared.trans (fusedWeighted_memory 1536 rest eq lt e t e.weighted lane.val).symm

#axiomsClean mixedWeighted_pair

end
end VeriTile.Triton.FP.RouterScratch
