import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainSigmoidMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] plainSigmoidRun

theorem plainSigmoid_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (word0 : Agree 32768 s t "input0" "input0")
    : Nonempty (SharedWrite (model rest eq lt) b (plainSigmoid d).surfaceBody (plainSigmoid e).surfaceBody
      d.sigmoid e.sigmoid 32768 s t) := by
  simp only [plainSigmoid_source]
  let first := plainSigmoidRun 32768 rest eq lt d s
  let second := plainSigmoidRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,plainSigmoid_safe 32768 (by decide) rest eq lt d s b (lb .sigmoid (by decide)) (lb .input (by decide))⟩,
    ⟨second.property,plainSigmoid_safe 32768 (by decide) rest eq lt e t b (rb .sigmoid (by decide)) (rb .input (by decide))⟩,
    ?_,?_,plainSigmoid_agree 32768 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact plainSigmoid_frame 32768 rest eq lt d s q i (outside (d.sigmoid,32768) (by simp))
  · intro q i outside
    exact plainSigmoid_frame 32768 rest eq lt e t q i (outside (e.sigmoid,32768) (by simp))

#axiomsClean plainSigmoid_pair

end
end VeriTile.Triton.FP.RouterScratch
