import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedTotalPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedGuardedTotalPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedNormalizedPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedWeightedPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedScatterPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedOutputPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedSelect

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

def biasedCompleteCode (d : Scratch) : List ComputeStmt :=
  biasedSelectCode d ++
  (biasedTotal d).surfaceBody ++
  (biasedGuardedTotal d).surfaceBody ++
  (biasedNormalized d).surfaceBody ++
  (biasedWeighted d).surfaceBody ++
  (biasedScattered d).surfaceBody ++
  (biasedOutput d).surfaceBody

def biasedCompleteWritten : List Slot := [.nan, .sigmoid, .expertBias, .isnan, .clean, .sortedValue, .sortedIndex, .gathered, .total, .guardedTotal, .normalized, .weighted, .scattered, .out]
def biasedCompleteKnown : List Slot := [.out, .scattered, .weighted, .normalized, .guardedTotal, .total, .gathered, .sortedIndex, .sortedValue, .clean, .isnan, .expertBias, .sigmoid, .nan, .input]

theorem biasedComplete_executes {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b) (rb : Bounds Bool.true e b)
    (dn : Function.Injective (Slot.region d)) (en : Function.Injective (Slot.region e)) (s t : State α)
    (prior : Schedule (model rest eq lt) b d e (biasedSelectCode d) (biasedSelectCode e)
      biasedSelectWritten biasedSelectKnown s t) :
    Nonempty (Schedule (model rest eq lt) b d e (biasedCompleteCode d) (biasedCompleteCode e)
      biasedCompleteWritten biasedCompleteKnown s t) := by
  obtain ⟨stepTotal⟩ := biasedTotal_pair rest eq lt d e b lb rb prior.left prior.right
    (prior.knownEqual .gathered (by decide))
  let afterTotal := prior.add dn en .total stepTotal
  obtain ⟨stepGuardedTotal⟩ := biasedGuardedTotal_pair rest eq lt d e b lb rb afterTotal.left afterTotal.right
    (afterTotal.knownEqual .total (by decide))
  let afterGuardedTotal := afterTotal.add dn en .guardedTotal stepGuardedTotal
  obtain ⟨stepNormalized⟩ := biasedNormalized_pair rest eq lt d e b lb rb afterGuardedTotal.left afterGuardedTotal.right
    (afterGuardedTotal.knownEqual .gathered (by decide))
    (afterGuardedTotal.knownEqual .guardedTotal (by decide))
  let afterNormalized := afterGuardedTotal.add dn en .normalized stepNormalized
  obtain ⟨stepWeighted⟩ := biasedWeighted_pair rest eq lt d e b lb rb afterNormalized.left afterNormalized.right
    (afterNormalized.knownEqual .normalized (by decide))
  let afterWeighted := afterNormalized.add dn en .weighted stepWeighted
  obtain ⟨stepScattered⟩ := biasedScatter_pair rest eq lt d e b lb rb afterWeighted.left afterWeighted.right
    (afterWeighted.knownEqual .sortedIndex (by decide))
    (afterWeighted.knownEqual .weighted (by decide))
  let afterScattered := afterWeighted.add dn en .scattered stepScattered
  obtain ⟨stepOutput⟩ := biasedOutput_pair rest eq lt d e b lb rb afterScattered.left afterScattered.right
    (afterScattered.knownEqual .scattered (by decide))
  let afterOutput := afterScattered.add dn en .out stepOutput
  refine ⟨?_⟩
  simpa only [List.append_assoc,List.nil_append,biasedCompleteCode] using afterOutput

#axiomsClean biasedComplete_executes

end
end VeriTile.Triton.FP.RouterScratch
