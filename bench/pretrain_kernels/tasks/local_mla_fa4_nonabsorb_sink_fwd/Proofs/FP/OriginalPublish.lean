import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkOriginal62OutputCopy

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.OriginalPublish

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (bf model nan16)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
  (widthOriginal62 runOriginal62 safeOriginal62 stageWordsOriginal62)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

private theorem source :
    (widthOriginal62 131072).surfaceBody = (Kernels.original.surfaceBody.drop 345).take 4 := rfl

attribute [local irreducible] runOriginal62 in
private theorem publish (rest : Algebra Word) (limits : RegionName → Nat)
    (s : State Word) (rows : Nat) (rowsFit : rows ≤ 131072) (positive : 0 < rows)
    (loadCapacity : 131072 ≤ limits "vmm_4") (storeCapacity : rows ≤ limits "out")
    (word : s.mem "vmm_4" 0 = bf nan16) :
    ∃ t, Trace (model rest) limits (widthOriginal62 rows).surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  let next := runOriginal62 rest rows s
  exact ⟨next.val, ⟨next.property, safeOriginal62 rest rows s limits loadCapacity rowsFit storeCapacity⟩,
    stageWordsOriginal62 rest rows s positive word⟩

theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (loadCapacity : 131072 ≤ limits "vmm_4") (storeCapacity : 131072 ≤ limits "out")
    (word : s.mem "vmm_4" 0 = bf nan16) :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 345).take 4) s t ∧
      t.mem "out" 0 = bf nan16 := by
  rw [← source]
  exact publish rest limits s 131072 (Nat.le_refl _) (by decide) loadCapacity storeCapacity word

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.OriginalPublish
