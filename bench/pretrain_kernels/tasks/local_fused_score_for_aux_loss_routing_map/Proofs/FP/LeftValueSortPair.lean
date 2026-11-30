import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftValueCommit
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.Schedule
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural
open StableTopKScratch (Trace Frames SharedWrite)
noncomputable section
set_option maxRecDepth 19500
set_option maxHeartbeats 7400000


theorem auxLeftValue_sorted {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (b : RegionName→Nat) (hclean : 32768≤b d.clean) (hstore : 32768≤b d.sortedValue)
    (s : State α) (data : Clean α) (cells : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace (model rest eq lt) b (auxLeftSortedValue d).surfaceBody s t ∧
      Frames [(d.sortedValue,32768)] s t ∧
      ∀ i : Fin 32768, t.mem d.sortedValue i.val=Cell.mk .real (auxLeftValueStored (model rest eq lt) data (computeCut (selectedRanks (computeRank eq lt data 128)) 128) i) := by
  let M := model rest eq lt
  let count := computeCut (selectedRanks (computeRank eq lt data 128)) 128
  obtain ⟨mid,ran,ready,mem⟩ := auxLeftValue_selects rest eq lt d s b hclean data cells
  have h : TailReady 32768 auxLeftValueRanks auxLeftValueCuts mid count := ⟨ready.z,ready.count⟩
  have normalized (i : Fin 32768) : (mid.mem d.clean i.val).read .real=data i := by
    rw [mem]
    exact cells i
  obtain ⟨u,published,frame,words⟩ := auxLeftValue_publish 32768 M d mid count h b hclean hstore (load_identity rest eq lt) data normalized
  refine ⟨u,?_,?_,words⟩
  · rw [auxLeftValue_code,auxLeftValue_tail_code]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

#axiomsClean auxLeftValue_sorted

end
end VeriTile.Triton.FP.RouterScratch
