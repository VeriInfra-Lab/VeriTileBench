import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightValuePublish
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

theorem auxRightValue_publish {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (s : State α) (counts : Values α .int [n]) (loaded : TailReady n auxRightValueRanks auxRightValueCuts s counts)
    (b : RegionName→Nat) (hread : 32768≤b d.clean) (hwrite : n≤b d.sortedValue)
    (loads : M.fp32Load=id)
    (data : Clean α) (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=data i) :
    ∃ t, Trace M b (auxRightValueTailCode n d) s t ∧ Frames [(d.sortedValue,n)] s t ∧
      ∀ i : Fin n, t.mem d.sortedValue i.val=Cell.mk .real (auxRightValueStored M data counts i) := by
  let endState := auxRightValueTailRun n M d s counts loaded
  refine ⟨endState.val,⟨endState.property,auxRightValueTailSafe n M d s counts loaded b hread hwrite⟩,?_,
    auxRightValueTailCell n M d s counts loaded loads data read⟩
  intro r i outside
  exact auxRightValueTailFrame n M d s counts loaded r i (outside (d.sortedValue,n) (by simp))

#axiomsClean auxRightValue_publish
end
end VeriTile.Triton.FP.RouterScratch
