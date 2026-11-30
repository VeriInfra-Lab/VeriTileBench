import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedOutputMap
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7300000

attribute [local irreducible] biasedOutputRun

theorem biasedOutput_pair {α : Type} [Inhabited α]
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b)
    (rb : Bounds Bool.true e b)
    (s t : State α)
    (word0 : Agree 32768 s t d.scattered e.scattered)
    : Nonempty (SharedWrite (model rest eq lt) b (biasedOutput d).surfaceBody (biasedOutput e).surfaceBody
      "out" "out" 32768 s t) := by
  simp only [biasedOutput_source]
  let first := biasedOutputRun 32768 rest eq lt d s
  let second := biasedOutputRun 32768 rest eq lt e t
  refine ⟨⟨first.val,second.val,
    ⟨first.property,biasedOutput_safe 32768 (by decide) rest eq lt d s b (lb .out (by decide)) (lb .scattered (by decide))⟩,
    ⟨second.property,biasedOutput_safe 32768 (by decide) rest eq lt e t b (rb .out (by decide)) (rb .scattered (by decide))⟩,
    ?_,?_,biasedOutput_agree 32768 (by decide) rest eq lt d e s t word0⟩⟩
  · intro q i outside
    exact biasedOutput_frame 32768 rest eq lt d s q i (outside ("out",32768) (by simp))
  · intro q i outside
    exact biasedOutput_frame 32768 rest eq lt e t q i (outside ("out",32768) (by simp))

#axiomsClean biasedOutput_pair

end
end VeriTile.Triton.FP.RouterScratch
