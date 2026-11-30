import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortPublication

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem sort_values {α : Type} [Inhabited α] (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (b : RegionName→Nat) (access : PrefixBounds d b) (s : State α) (data : Clean α)
    (cells : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=data i) :
    ∃ t, Trace (model rest eq lt) b (stage3 d).surfaceBody s t ∧
      Frames [(d.sortedValue,1048576)] s t ∧
      ∀ i : Fin 1048576, t.mem d.sortedValue i.val=
        Cell.mk .bf16 (storedRankValue (model rest eq lt) data (sortedCount eq lt data) i) := by
  let M := model rest eq lt
  obtain ⟨mid,ran,ready,mem⟩ := value_selects rest eq lt d s b access.clean data cells
  have h : TailReady 1048576 valueRanks valueCuts mid (sortedCount eq lt data) := ⟨ready.z,ready.count⟩

  have normalized : ∀ i : Fin 1048576, (mid.mem d.clean i.val).read .bf16=data i := by
    intro i
    rw [mem]
    exact cells i
  obtain ⟨t,published,frame,words⟩ :=
    publish_values 1048576 M d mid (sortedCount eq lt data) h b access.clean access.sortedValues data normalized
  refine ⟨t,?_,?_,words⟩
  · rw [value_code,value_tail_code]
    exact ran.concat published
  · intro r i outside
    exact (frame r i outside).trans (congrFun (congrFun mem r) i)

#axiomsClean sort_values

end
end VeriTile.Triton.FP.StableTopKScratch
