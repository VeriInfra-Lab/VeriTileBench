import bench.pretrain_kernels.tasks.local_route.Proofs.FP.NanPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainSigmoidPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIsnanPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainCleanPair

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

def plainPrepareCode (d : Scratch) : List ComputeStmt :=
  (plainNan d).surfaceBody ++
  (plainSigmoid d).surfaceBody ++
  (plainIsnan d).surfaceBody ++
  (plainClean d).surfaceBody

def plainPrepareWritten : List Slot := [.nan, .sigmoid, .isnan, .clean]
def plainPrepareKnown : List Slot := [.clean, .isnan, .sigmoid, .nan, .input]

theorem plainPrepare_executes {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b) (rb : Bounds Bool.false e b)
    (dn : Function.Injective (Slot.region d)) (en : Function.Injective (Slot.region e)) (s t : State α)
    (input : Agree 32768 s t "input0" "input0") :
    Nonempty (Schedule (model rest eq lt) b d e (plainPrepareCode d) (plainPrepareCode e)
      plainPrepareWritten plainPrepareKnown s t) := by
  let initial := Schedule.empty (model rest eq lt) b d e s t input
  obtain ⟨stepNan⟩ := plainNan_pair rest eq lt d e b (lb .nan (by decide)) (rb .nan (by decide)) initial.left initial.right
  let afterNan := initial.add dn en .nan stepNan
  obtain ⟨stepSigmoid⟩ := plainSigmoid_pair rest eq lt d e b lb rb afterNan.left afterNan.right
    (afterNan.knownEqual .input (by decide))
  let afterSigmoid := afterNan.add dn en .sigmoid stepSigmoid
  obtain ⟨stepIsnan⟩ := plainIsnan_pair rest eq lt d e b lb rb afterSigmoid.left afterSigmoid.right
    (afterSigmoid.knownEqual .sigmoid (by decide))
  let afterIsnan := afterSigmoid.add dn en .isnan stepIsnan
  obtain ⟨stepClean⟩ := plainClean_pair rest eq lt d e b lb rb afterIsnan.left afterIsnan.right
    (afterIsnan.knownEqual .isnan (by decide))
    (afterIsnan.knownEqual .nan (by decide))
    (afterIsnan.knownEqual .sigmoid (by decide))
  let afterClean := afterIsnan.add dn en .clean stepClean
  refine ⟨?_⟩
  simpa only [List.append_assoc,List.nil_append,plainPrepareCode] using afterClean

#axiomsClean plainPrepare_executes

end
end VeriTile.Triton.FP.RouterScratch
