import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceJoinSource.BeforeInputGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceJoin

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceJoinSource (names limits slice targetBody)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 17000000
attribute [local irreducible] relabel

private abbrev nan := bf (FP.Value.qNaN .bf16)

theorem execute (rest : Algebra Word) (s : State Word) (key : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (local_mla_fa4_nonabsorb_dx.ReferenceTail.backend rest) limits (slice targetBody 458 45) s t ∧
      t.mem "vcat_5" 0 = nan := by
  have oldName : names.symm.regions "vbmm_4" = "vbmm_6" := by decide +kernel
  have oldKey := (oldName ▸ relabel_mem names.symm s "vbmm_4" 0).trans key
  obtain ⟨t, ran, word⟩ := local_mla_fa4_nonabsorb_dx.ReferenceTail.join_adjoint rest (relabel names.symm s) oldKey
  have new := ReferenceJoinSource.BeforeInputGradient.transport (local_mla_fa4_nonabsorb_dx.ReferenceTail.backend rest) s t ran
  have output : names.regions "vcat_6" = "vcat_5" := by decide +kernel
  refine ⟨relabel names t, new, ?_⟩
  rw [← output, relabel_mem]
  exact word

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceJoin
