import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateIndexCommit
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7400000


theorem fusedIndex_sorted {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (b : RegionName→Nat) (hclean : 32768≤b d.clean) (hstore : 32768≤b d.sortedIndex)
    (s : State α) (data : Clean α) (cells : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace (model rest eq lt) b (fusedSortedIndex d).surfaceBody s t ∧
      Frames [(d.sortedIndex,32768)] s t ∧
      ∀ i : Fin 32768, t.mem d.sortedIndex i.val=Cell.mk .int ((computeCut (selectedRanks (computeRank eq lt data 128)) 128) (i,PUnit.unit)) := by
  let M := model rest eq lt
  let count := computeCut (selectedRanks (computeRank eq lt data 128)) 128
  obtain ⟨mid,ran,ready,mem⟩ := fusedIndex_selects rest eq lt d s b hclean data cells
  have h : TailReady 32768 fusedIndexRanks fusedIndexCuts mid count := ⟨ready.z,ready.count⟩
  obtain ⟨u,published,frame,words⟩ := fusedIndex_publish 32768 M d mid count h b hstore
  refine ⟨u,?_,?_,words⟩
  · rw [fusedIndex_code,fusedIndex_tail_code]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

theorem fusedIndexSort_pair {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d e : Scratch) (b : RegionName→Nat)
    (lb : Bounds Bool.false d b)
    (rb : Bounds Bool.false e b)
    (s t : State α)
    (words : Agree 32768 s t d.clean e.clean) :
    Nonempty (SharedWrite (model rest eq lt) b (fusedSortedIndex d).surfaceBody
      (fusedSortedIndex e).surfaceBody d.sortedIndex e.sortedIndex 32768 s t) := by
  let data : Clean α := fun i=>(s.mem d.clean i.val).read .real
  obtain ⟨u,ur,uf,uw⟩ := fusedIndex_sorted rest eq lt d b (lb .clean (by decide)) (lb .sortedIndex (by decide)) s data (fun _=>rfl)
  obtain ⟨v,vr,vf,vw⟩ := fusedIndex_sorted rest eq lt e b (rb .clean (by decide)) (rb .sortedIndex (by decide)) t data
    (fun i=>congrArg (Cell.read .real) (words i).symm)
  exact ⟨⟨u,v,ur,vr,uf,vf,fun i=>(uw i).trans (vw i).symm⟩⟩

#axiomsClean fusedIndex_sorted
#axiomsClean fusedIndexSort_pair

end
end VeriTile.Triton.FP.RouterScratch
