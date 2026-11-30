import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceTailSource.InputGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceWrite

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceTailSource (names limits slice targetBody)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17000000
attribute [local irreducible] relabel

private abbrev nan := bf (FP.Value.qNaN .bf16)

theorem execute (rest : Algebra Word) (s : State Word) (atKey : s.mem "vcat_5" 0 = nan) :
    ∃ t, Trace (local_mla_fa4_nonabsorb_dx.ReferenceTail.backend rest) limits (slice targetBody 503 188) s t ∧
      t.mem "out" 0 = nan := by
  have keyName : names.regions "vcat_6" = "vcat_5" := by decide +kernel
  have back : names.symm.regions "vcat_5" = "vcat_6" := by
    change names.regions.symm "vcat_5" = "vcat_6"
    rw [← keyName, Equiv.symm_apply_apply]
  have oldKey := (back ▸ relabel_mem names.symm s "vcat_5" 0).trans atKey
  obtain ⟨t, old, word⟩ := local_mla_fa4_nonabsorb_dx.ReferenceTail.execute rest (relabel names.symm s) oldKey
  have new := ReferenceTailSource.InputGradient.transport (local_mla_fa4_nonabsorb_dx.ReferenceTail.backend rest) s t old
  have output : names.symm.regions "out" = "out" := by decide +kernel
  exact ⟨relabel names t, new, (output ▸ relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceWrite
