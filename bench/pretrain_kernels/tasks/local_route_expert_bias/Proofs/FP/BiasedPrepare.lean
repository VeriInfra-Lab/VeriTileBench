import bench.pretrain_kernels.tasks.local_route.Proofs.FP.NanPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedSigmoidPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedExpertBiasPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedIsnanPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedCleanPair

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

def biasedPrepareCode (d : Scratch) : List ComputeStmt :=
  (biasedNan d).surfaceBody ++
  (biasedSigmoid d).surfaceBody ++
  (biasedExpertBias d).surfaceBody ++
  (biasedIsnan d).surfaceBody ++
  (biasedClean d).surfaceBody

def biasedPrepareWritten : List Slot := [.nan, .sigmoid, .expertBias, .isnan, .clean]
def biasedPrepareKnown : List Slot := [.clean, .isnan, .expertBias, .sigmoid, .nan, .input]

theorem biasedPrepare_executes {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b) (rb : Bounds Bool.true e b)
    (dn : Function.Injective (Slot.region d)) (en : Function.Injective (Slot.region e)) (s t : State α)
    (input : Agree 32768 s t "input0" "input0") :
    Nonempty (Schedule (model rest eq lt) b d e (biasedPrepareCode d) (biasedPrepareCode e)
      biasedPrepareWritten biasedPrepareKnown s t) := by
  let initial := Schedule.empty (model rest eq lt) b d e s t input
  obtain ⟨stepNan⟩ := biasedNan_pair rest eq lt d e b (lb .nan (by decide)) (rb .nan (by decide)) initial.left initial.right
  let afterNan := initial.add dn en .nan stepNan
  obtain ⟨stepSigmoid⟩ := biasedSigmoid_pair rest eq lt d e b lb rb afterNan.left afterNan.right
    (afterNan.knownEqual .input (by decide))
  let afterSigmoid := afterNan.add dn en .sigmoid stepSigmoid
  obtain ⟨stepExpertBias⟩ := biasedExpertBias_pair rest eq lt d e b lb rb afterSigmoid.left afterSigmoid.right
    (afterSigmoid.knownEqual .sigmoid (by decide))
  let afterExpertBias := afterSigmoid.add dn en .expertBias stepExpertBias
  obtain ⟨stepIsnan⟩ := biasedIsnan_pair rest eq lt d e b lb rb afterExpertBias.left afterExpertBias.right
    (afterExpertBias.knownEqual .expertBias (by decide))
  let afterIsnan := afterExpertBias.add dn en .isnan stepIsnan
  obtain ⟨stepClean⟩ := biasedClean_pair rest eq lt d e b lb rb afterIsnan.left afterIsnan.right
    (afterIsnan.knownEqual .isnan (by decide))
    (afterIsnan.knownEqual .nan (by decide))
    (afterIsnan.knownEqual .expertBias (by decide))
  let afterClean := afterIsnan.add dn en .clean stepClean
  refine ⟨?_⟩
  simpa only [List.append_assoc,List.nil_append,biasedPrepareCode] using afterClean

#axiomsClean biasedPrepare_executes

end
end VeriTile.Triton.FP.RouterScratch
