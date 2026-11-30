import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainOutputMap
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateOutputMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000



theorem fusedOutput_memory {α : Type} [Inhabited α] (rows : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) (r : RegionName) (i : Nat) :
    (fusedOutputRun rows rest eq lt d s).val.mem r i =
      (plainOutputRun rows rest eq lt d s).val.mem r i := by
  by_cases outside : r ≠ "out" ∨ rows ≤ i
  · rw [fusedOutput_frame rows rest eq lt d s r i outside,
      plainOutput_frame rows rest eq lt d s r i outside]
  · simp only [not_or,not_not,not_le] at outside
    rcases outside with ⟨rfl, inside⟩
    simp only [fusedOutputRun,plainOutputRun]

attribute [local irreducible] plainOutputRun fusedOutputRun in
theorem mixedOutput_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.scattered e.scattered)
    : Nonempty (SharedWrite (model rest eq lt) b (plainOutput d).surfaceBody (fusedOutput e).surfaceBody
      "out" "out" 32768 s t) := by
  simp only [plainOutput_source,fusedOutput_source]
  let first := plainOutputRun 32768 rest eq lt d s
  let second := fusedOutputRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainOutput_safe 32768 (by decide) rest eq lt d s b (lb .out (by decide)) (lb .scattered (by decide))⟩,
    ⟨second.property,fusedOutput_safe 32768 (by decide) rest eq lt e t b (rb .out (by decide)) (rb .scattered (by decide))⟩,
    ?_,?_,?_⟩⟩
  · intro q i outside
    exact plainOutput_frame 32768 rest eq lt d s q i (outside ("out",32768) (by simp))
  · intro q i outside
    exact fusedOutput_frame 32768 rest eq lt e t q i (outside ("out",32768) (by simp))
  · intro lane
    have shared := plainOutput_agree 32768 (by decide) rest eq lt d e s t word0 lane
    exact shared.trans (fusedOutput_memory 32768 rest eq lt e t "out" lane.val).symm

#axiomsClean mixedOutput_pair

end
end VeriTile.Triton.FP.RouterScratch
