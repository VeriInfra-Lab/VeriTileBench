import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainTotalPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainGuardedTotalPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainNormalizedPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainWeightedPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainScatterPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainOutputPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainSelect

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

def plainCompleteCode (d : Scratch) : List ComputeStmt :=
  plainSelectCode d ++
  (plainTotal d).surfaceBody ++
  (plainGuardedTotal d).surfaceBody ++
  (plainNormalized d).surfaceBody ++
  (plainWeighted d).surfaceBody ++
  (plainScattered d).surfaceBody ++
  (plainOutput d).surfaceBody

def plainCompleteWritten : List Slot := [.nan, .sigmoid, .isnan, .clean, .sortedValue, .sortedIndex, .gathered, .total, .guardedTotal, .normalized, .weighted, .scattered, .out]
def plainCompleteKnown : List Slot := [.out, .scattered, .weighted, .normalized, .guardedTotal, .total, .gathered, .sortedIndex, .sortedValue, .clean, .isnan, .sigmoid, .nan, .input]

theorem plainComplete_executes {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b) (rb : Bounds Bool.false e b)
    (dn : Function.Injective (Slot.region d)) (en : Function.Injective (Slot.region e)) (s t : State α)
    (prior : Schedule (model rest eq lt) b d e (plainSelectCode d) (plainSelectCode e)
      plainSelectWritten plainSelectKnown s t) :
    Nonempty (Schedule (model rest eq lt) b d e (plainCompleteCode d) (plainCompleteCode e)
      plainCompleteWritten plainCompleteKnown s t) := by
  obtain ⟨stepTotal⟩ := plainTotal_pair rest eq lt d e b lb rb prior.left prior.right
    (prior.knownEqual .gathered (by decide))
  let afterTotal := prior.add dn en .total stepTotal
  obtain ⟨stepGuardedTotal⟩ := plainGuardedTotal_pair rest eq lt d e b lb rb afterTotal.left afterTotal.right
    (afterTotal.knownEqual .total (by decide))
  let afterGuardedTotal := afterTotal.add dn en .guardedTotal stepGuardedTotal
  obtain ⟨stepNormalized⟩ := plainNormalized_pair rest eq lt d e b lb rb afterGuardedTotal.left afterGuardedTotal.right
    (afterGuardedTotal.knownEqual .gathered (by decide))
    (afterGuardedTotal.knownEqual .guardedTotal (by decide))
  let afterNormalized := afterGuardedTotal.add dn en .normalized stepNormalized
  obtain ⟨stepWeighted⟩ := plainWeighted_pair rest eq lt d e b lb rb afterNormalized.left afterNormalized.right
    (afterNormalized.knownEqual .normalized (by decide))
  let afterWeighted := afterNormalized.add dn en .weighted stepWeighted
  obtain ⟨stepScattered⟩ := plainScatter_pair rest eq lt d e b lb rb afterWeighted.left afterWeighted.right
    (afterWeighted.knownEqual .sortedIndex (by decide))
    (afterWeighted.knownEqual .weighted (by decide))
  let afterScattered := afterWeighted.add dn en .scattered stepScattered
  obtain ⟨stepOutput⟩ := plainOutput_pair rest eq lt d e b lb rb afterScattered.left afterScattered.right
    (afterScattered.knownEqual .scattered (by decide))
  let afterOutput := afterScattered.add dn en .out stepOutput
  refine ⟨?_⟩
  simpa only [List.append_assoc,List.nil_append,plainCompleteCode] using afterOutput

#axiomsClean plainComplete_executes

end
end VeriTile.Triton.FP.RouterScratch
