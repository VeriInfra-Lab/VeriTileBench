import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortPublication

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem sort_indices {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (b : RegionName→Nat) (access : PrefixBounds d b) (s : State α) (data : Clean α)
    (cells : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=data i) :
    ∃ t, Trace (model rest eq lt) b (stage4 d).surfaceBody s t ∧
      Frames [(d.sortedIndex,1048576)] s t ∧
      ∀ i : Fin 1048576, t.mem d.sortedIndex i.val=
        Cell.mk .int (sortedCount eq lt data (i,PUnit.unit)) := by
  let M := model rest eq lt
  obtain ⟨mid,ran,ready,mem⟩ := index_selects rest eq lt d s b access.clean data cells
  have h : TailReady 1048576 indexRanks indexCuts mid (sortedCount eq lt data) := ⟨ready.z,ready.count⟩

  obtain ⟨t,published,frame,words⟩ :=
    publish_indices 1048576 M d mid (sortedCount eq lt data) h b access.sortedIndex
  refine ⟨t,?_,?_,words⟩
  · rw [index_code,index_tail_code]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

#axiomsClean sort_indices

end
end VeriTile.Triton.FP.StableTopKScratch
