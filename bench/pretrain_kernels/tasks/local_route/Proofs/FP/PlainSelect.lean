import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainValueSortPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIndexSortPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainGatherPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainPrepare

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

def plainSelectCode (d : Scratch) : List ComputeStmt :=
  plainPrepareCode d ++
  (plainSortedValue d).surfaceBody ++
  (plainSortedIndex d).surfaceBody ++
  (plainGathered d).surfaceBody

def plainSelectWritten : List Slot := [.nan, .sigmoid, .isnan, .clean, .sortedValue, .sortedIndex, .gathered]
def plainSelectKnown : List Slot := [.gathered, .sortedIndex, .sortedValue, .clean, .isnan, .sigmoid, .nan, .input]

theorem plainSelect_executes {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b) (rb : Bounds Bool.false e b)
    (dn : Function.Injective (Slot.region d)) (en : Function.Injective (Slot.region e)) (s t : State α)
    (prior : Schedule (model rest eq lt) b d e (plainPrepareCode d) (plainPrepareCode e)
      plainPrepareWritten plainPrepareKnown s t) :
    Nonempty (Schedule (model rest eq lt) b d e (plainSelectCode d) (plainSelectCode e)
      plainSelectWritten plainSelectKnown s t) := by
  obtain ⟨stepSortedValue⟩ := plainValueSort_pair rest eq lt d e b lb rb prior.left prior.right
    (prior.knownEqual .clean (by decide))
  let afterSortedValue := prior.add dn en .sortedValue stepSortedValue
  obtain ⟨stepSortedIndex⟩ := plainIndexSort_pair rest eq lt d e b lb rb afterSortedValue.left afterSortedValue.right
    (afterSortedValue.knownEqual .clean (by decide))
  let afterSortedIndex := afterSortedValue.add dn en .sortedIndex stepSortedIndex
  obtain ⟨stepGathered⟩ := plainGather_pair rest eq lt d e b lb rb afterSortedIndex.left afterSortedIndex.right
    (afterSortedIndex.knownEqual .sigmoid (by decide))
    (afterSortedIndex.knownEqual .sortedIndex (by decide))
  let afterGathered := afterSortedIndex.add dn en .gathered stepGathered
  refine ⟨?_⟩
  simpa only [List.append_assoc,List.nil_append,plainSelectCode] using afterGathered

#axiomsClean plainSelect_executes

end
end VeriTile.Triton.FP.RouterScratch
