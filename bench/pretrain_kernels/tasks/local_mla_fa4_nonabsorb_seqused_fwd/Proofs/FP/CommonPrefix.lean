import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.CandidateCommon.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.ReferenceFull.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidatePreparation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.CommonPrefix
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model MemoryAs read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_cp_absorb_fwd.ProjectionSource (machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 18500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
private abbrev body := Kernels.candidate.surfaceBody

open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth withKeyWidth)
open VeriTile.Triton.FP.NonAbsorbWideScore (nan16)
private theorem literal_width (rest : Algebra Word) :
    (machine rest).literal (some .fp32) .real 512.0 = FP.PermutePair.store32 keyWidth := by
  exact local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource.literal_width rest
theorem reference (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine rest) bounds Kernels.original.surfaceBody (job.initial WitnessInput.sample) t ∧
      t.mem "out" 32768 = bf nan16 := by
  obtain ⟨t,run,word⟩ := local_mla_fa4_absorb_seqused_fwd.ReferenceExecution.execute (withKeyWidth rest) job (literal_width rest)
  have done := ReferenceFull.Block.transport (machine rest) (job.initial WitnessInput.sample) t run
  exact ⟨_,done,word⟩

theorem candidate (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (machine rest) bounds (body.take 329) (job.initial WitnessInput.sample) t ∧
      local_mla_fa4_absorb_seqused_fwd.CandidatePreparation.Prefix t := by
  obtain ⟨t,run,ready⟩ := local_mla_fa4_absorb_seqused_fwd.CandidatePreparation.execute (withKeyWidth rest) (job.initial WitnessInput.sample)
    (WitnessInput.parameters job) (WitnessInput.tokens_all job) (literal_width rest)
  exact ⟨_,CandidateCommon.Block.transport (machine rest) _ t run,ready⟩
#axiomsClean reference
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.CommonPrefix
