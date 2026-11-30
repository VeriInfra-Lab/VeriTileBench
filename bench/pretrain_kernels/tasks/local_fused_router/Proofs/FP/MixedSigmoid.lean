import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainSigmoidMap
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSigmoidMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000



theorem fusedSigmoid_memory {α : Type} [Inhabited α] (rows : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (r : RegionName) (i : Nat) :
    (fusedSigmoidRun rows rest eq lt d s).val.mem r i =
      (plainSigmoidRun rows rest eq lt d s).val.mem r i := by
  by_cases outside : r ≠ d.sigmoid ∨ rows ≤ i
  · rw [fusedSigmoid_frame rows rest eq lt d s r i outside,
      plainSigmoid_frame rows rest eq lt d s r i outside]
  · simp only [not_or,not_not,not_le] at outside
    rcases outside with ⟨rfl, inside⟩
    simp only [fusedSigmoidRun,plainSigmoidRun] <;>
      rw [dense_at rows d.sigmoid _ _ i inside, dense_at rows d.sigmoid _ _ i inside]

attribute [local irreducible] plainSigmoidRun fusedSigmoidRun in
theorem mixedSigmoid_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 32768 s t "input0" "input0")
    : Nonempty (SharedWrite (model rest eq lt) b (plainSigmoid d).surfaceBody (fusedSigmoid e).surfaceBody
      d.sigmoid e.sigmoid 32768 s t) := by
  simp only [plainSigmoid_source,fusedSigmoid_source]
  let first := plainSigmoidRun 32768 rest eq lt d s
  let second := fusedSigmoidRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainSigmoid_safe 32768 (by decide) rest eq lt d s b (lb .sigmoid (by decide)) (lb .input (by decide))⟩,
    ⟨second.property,fusedSigmoid_safe 32768 (by decide) rest eq lt e t b (rb .sigmoid (by decide)) (rb .input (by decide))⟩,
    ?_,?_,?_⟩⟩
  · intro q i outside
    exact plainSigmoid_frame 32768 rest eq lt d s q i (outside (d.sigmoid,32768) (by simp))
  · intro q i outside
    exact fusedSigmoid_frame 32768 rest eq lt e t q i (outside (e.sigmoid,32768) (by simp))
  · intro lane
    have shared := plainSigmoid_agree 32768 (by decide) rest eq lt d e s t word0 lane
    exact shared.trans (fusedSigmoid_memory 32768 rest eq lt e t e.sigmoid lane.val).symm

#axiomsClean mixedSigmoid_pair

end
end VeriTile.Triton.FP.RouterScratch
