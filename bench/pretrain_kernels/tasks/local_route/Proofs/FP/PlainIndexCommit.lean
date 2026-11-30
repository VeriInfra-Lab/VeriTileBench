import bench.pretrain_kernels.tasks.local_route.Proofs.FP.PlainIndexPublish
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open StableTopKScratch (Trace Frames)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

theorem plainIndex_publish {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (s : State α) (counts : Values α .int [n]) (loaded : TailReady n plainIndexRanks plainIndexCuts s counts)
    (b : RegionName→Nat) (hwrite : n≤b d.sortedIndex) :
    ∃ t, Trace M b (plainIndexTailCode n d) s t ∧ Frames [(d.sortedIndex,n)] s t ∧
      ∀ i : Fin n, t.mem d.sortedIndex i.val=Cell.mk .int (counts (i,PUnit.unit)) := by
  let endState := plainIndexTailRun n M d s counts loaded
  refine ⟨endState.val,⟨endState.property,plainIndexTailSafe n M d s counts loaded b hwrite⟩,?_,
    plainIndexTailCell n M d s counts loaded⟩
  intro r i outside
  exact plainIndexTailFrame n M d s counts loaded r i (outside (d.sortedIndex,n) (by simp))

#axiomsClean plainIndex_publish
end
end VeriTile.Triton.FP.RouterScratch
