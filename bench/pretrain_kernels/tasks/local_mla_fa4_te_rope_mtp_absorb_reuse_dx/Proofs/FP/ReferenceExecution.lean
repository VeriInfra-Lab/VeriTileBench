import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_dx.Proofs.FP.ReferenceSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf arithmetic)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open ReferenceSource (donor target former limits slice names)

noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 24000000

private theorem donor_layout : donor = slice donor 0 777 := rfl
private theorem target_layout : slice target 0 777 = target := rfl

private theorem input_at {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sums : local_mla_fa4_absorb_varlen_dx.ReferenceTailDense.HasBf16Sums (arithmetic (primitive rest)))
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits target s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := backend rest
  obtain ⟨t, ran, word⟩ := local_mla_fa4_te_rope_mtp_absorb_dx.ReferenceExecution.execute rest (relabel names.symm s)
    (input_at input) sums divisor
  exact ⟨relabel names t, pin (ReferenceSource.execute M s t (pin ran donor_layout)) target_layout,
    (relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_dx.ReferenceExecution
