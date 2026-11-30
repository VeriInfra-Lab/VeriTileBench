import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.Prepare
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainValueSortPair
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIndexSortPair
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateValueSortPair
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateIndexSortPair
namespace VeriTile.Triton.FP.FusedRoute.Exact
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RouterScratch
open StableTopKScratch (Trace Frames SharedWrite Outside)
noncomputable section
set_option maxHeartbeats 12000000

def chooseOriginal :=
  (plainSortedValue originalScratch).surfaceBody ++ (plainSortedIndex originalScratch).surfaceBody

def chooseCandidate :=
  (fusedSortedValue fusedScratch).surfaceBody ++ (fusedSortedIndex fusedScratch).surfaceBody

structure Selection (rest : Algebra Value32) (b : RegionName→Nat) (s t x y : State Value32) : Prop where
  reference : Trace (selected rest) b chooseOriginal s x
  candidate : Trace (selected rest) b chooseCandidate t y
  indices : Agree 32768 x y originalScratch.sortedIndex fusedScratch.sortedIndex
  scores : Agree 32768 x y originalScratch.sigmoid fusedScratch.sigmoid
  originalFrame : Frames [(originalScratch.sortedValue,32768),(originalScratch.sortedIndex,32768)] s x
  candidateFrame : Frames [(fusedScratch.sortedValue,32768),(fusedScratch.sortedIndex,32768)] t y

theorem select (rest : Algebra Value32) (b : RegionName→Nat) (s t : State Value32)
    (lb : Bounds Bool.false originalScratch b) (rb : Bounds Bool.false fusedScratch b)
    (sigmoid : Agree 32768 s t originalScratch.sigmoid fusedScratch.sigmoid)
    (law : ∀ i : Fin 32768, (s.mem originalScratch.clean i.val).read .real =
      canonicalNaN ((t.mem fusedScratch.sigmoid i.val).read .real)) :
    ∃ x y, Selection rest b s t x y := by
  let data : Clean Value32 := fun i => (t.mem fusedScratch.sigmoid i.val).read .real
  obtain ⟨sv,svTrace,svFrame,_⟩ := plainValue_sorted (backend rest) numberEq numberLt originalScratch b
    (lb .clean (by decide)) (lb .sortedValue (by decide)) s (canonicalNaN ∘ data) law
  obtain ⟨tv,tvTrace,tvFrame,_⟩ := fusedValue_sorted (backend rest) numberEq numberLt fusedScratch b
    (rb .clean (by decide)) (rb .sortedValue (by decide)) t data (fun _=>rfl)
  have cleanAfter (i : Fin 32768) : (sv.mem originalScratch.clean i.val).read .real =
      (canonicalNaN ∘ data) i := by
    rw [svFrame originalScratch.clean i.val (by simp [Outside,originalScratch,plainScratch])]
    exact law i
  have rawAfter (i : Fin 32768) : (tv.mem fusedScratch.clean i.val).read .real=data i := by
    rw [tvFrame fusedScratch.clean i.val (by simp [Outside,fusedScratch,plainScratch])]
    rfl
  obtain ⟨x,sx,sf,xi⟩ := plainIndex_sorted (backend rest) numberEq numberLt originalScratch b
    (lb .clean (by decide)) (lb .sortedIndex (by decide)) sv (canonicalNaN ∘ data) cleanAfter
  obtain ⟨y,ty,tf,yi⟩ := fusedIndex_sorted (backend rest) numberEq numberLt fusedScratch b
    (rb .clean (by decide)) (rb .sortedIndex (by decide)) tv data rawAfter
  refine ⟨x,y,svTrace.concat sx,tvTrace.concat ty,?_,?_,svFrame.append sf,tvFrame.append tf⟩
  · intro i
    rw [xi i, yi i, ranks_unchanged data 128]
  · intro i
    rw [sf originalScratch.sigmoid i.val (by simp [Outside,originalScratch,plainScratch]),
      tf fusedScratch.sigmoid i.val (by simp [Outside,fusedScratch,plainScratch]),
      svFrame originalScratch.sigmoid i.val (by simp [Outside,originalScratch,plainScratch]),
      tvFrame fusedScratch.sigmoid i.val (by simp [Outside,fusedScratch,plainScratch])]
    exact sigmoid i

#axiomsClean select
end
end VeriTile.Triton.FP.FusedRoute.Exact
