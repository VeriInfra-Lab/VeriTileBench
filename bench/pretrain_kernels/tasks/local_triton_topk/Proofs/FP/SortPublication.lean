import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.SortedBase

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 14500
set_option maxHeartbeats 3500000

theorem publish_values {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (s : State α) (counts : Values α .int [n]) (loaded : TailReady n valueRanks valueCuts s counts)
    (b : RegionName→Nat) (hread : 1048576≤b d.clean) (hwrite : n≤b d.sortedValue)
    (data : Clean α) (read : ∀ i : Fin 1048576, (s.mem d.clean i.val).read .bf16=data i) :
    ∃ t, Trace M b (valueTailCode n d) s t ∧ Frames [(d.sortedValue,n)] s t ∧
      ∀ i : Fin n, t.mem d.sortedValue i.val=Cell.mk .bf16 (storedRankValue M data counts i) := by
  let endState := valueTailRun n M d s counts loaded
  refine ⟨endState.val,⟨endState.property,valueTailSafe n M d s counts loaded b hread hwrite⟩,?_,
    valueTailCell n M d s counts loaded data read⟩
  intro r i outside
  exact valueTailFrame n M d s counts loaded r i (outside (d.sortedValue,n) (by simp))

theorem publish_indices {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (s : State α) (counts : Values α .int [n]) (loaded : TailReady n indexRanks indexCuts s counts)
    (b : RegionName→Nat) (hwrite : n≤b d.sortedIndex) :
    ∃ t, Trace M b (indexTailCode n d) s t ∧ Frames [(d.sortedIndex,n)] s t ∧
      ∀ i : Fin n, t.mem d.sortedIndex i.val=Cell.mk .int (counts (i,PUnit.unit)) := by
  let endState := indexTailRun n M d s counts loaded
  refine ⟨endState.val,⟨endState.property,indexTailSafe n M d s counts loaded b hwrite⟩,?_,
    indexTailCell n M d s counts loaded⟩
  intro r i outside
  exact indexTailFrame n M d s counts loaded r i (outside (d.sortedIndex,n) (by simp))

#axiomsClean publish_values
#axiomsClean publish_indices
end
end VeriTile.Triton.FP.StableTopKScratch
