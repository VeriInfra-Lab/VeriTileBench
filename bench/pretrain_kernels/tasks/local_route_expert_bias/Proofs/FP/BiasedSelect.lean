import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedValueSortPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedIndexSortPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedGatherPair
import bench.pretrain_kernels.tasks.local_route_expert_bias.Proofs.FP.BiasedPrepare

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

def biasedSelectCode (d : Scratch) : List ComputeStmt :=
  biasedPrepareCode d ++
  (biasedSortedValue d).surfaceBody ++
  (biasedSortedIndex d).surfaceBody ++
  (biasedGathered d).surfaceBody

def biasedSelectWritten : List Slot := [.nan, .sigmoid, .expertBias, .isnan, .clean, .sortedValue, .sortedIndex, .gathered]
def biasedSelectKnown : List Slot := [.gathered, .sortedIndex, .sortedValue, .clean, .isnan, .expertBias, .sigmoid, .nan, .input]

theorem biasedSelect_executes {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.true d b) (rb : Bounds Bool.true e b)
    (dn : Function.Injective (Slot.region d)) (en : Function.Injective (Slot.region e)) (s t : State α)
    (prior : Schedule (model rest eq lt) b d e (biasedPrepareCode d) (biasedPrepareCode e)
      biasedPrepareWritten biasedPrepareKnown s t) :
    Nonempty (Schedule (model rest eq lt) b d e (biasedSelectCode d) (biasedSelectCode e)
      biasedSelectWritten biasedSelectKnown s t) := by
  obtain ⟨stepSortedValue⟩ := biasedValueSort_pair rest eq lt d e b lb rb prior.left prior.right
    (prior.knownEqual .clean (by decide))
  let afterSortedValue := prior.add dn en .sortedValue stepSortedValue
  obtain ⟨stepSortedIndex⟩ := biasedIndexSort_pair rest eq lt d e b lb rb afterSortedValue.left afterSortedValue.right
    (afterSortedValue.knownEqual .clean (by decide))
  let afterSortedIndex := afterSortedValue.add dn en .sortedIndex stepSortedIndex
  obtain ⟨stepGathered⟩ := biasedGather_pair rest eq lt d e b lb rb afterSortedIndex.left afterSortedIndex.right
    (afterSortedIndex.knownEqual .sigmoid (by decide))
    (afterSortedIndex.knownEqual .sortedIndex (by decide))
  let afterGathered := afterSortedIndex.add dn en .gathered stepGathered
  refine ⟨?_⟩
  simpa only [List.append_assoc,List.nil_append,biasedSelectCode] using afterGathered

#axiomsClean biasedSelect_executes

end
end VeriTile.Triton.FP.RouterScratch
