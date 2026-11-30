import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Log
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.MaskFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.MaskMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.MaskLast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.LogFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.LogMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.LogLast

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedForwardNormalize

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width offset)
open local_mla_fa4_absorb_varlen_dx.CandidateWideScore (area)
open local_mla_fa4_absorb_varlen_dx.ScoreNormalization
open CandidateTraceSource (names donorBody targetBody slice former limits)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 18000000

private def maskStart : Segment → Nat
  | .first => 361
  | .middle => 455
  | .last => 549

private def logStart : Segment → Nat
  | .first => 407
  | .middle => 501
  | .last => 595

abbrev maskCode (seg : Segment) := slice targetBody (maskStart seg) 38
abbrev logCode (seg : Segment) := slice targetBody (logStart seg) 11

abbrev RawScores (seg : Segment) (s : State Word) :=
  MemoryAs (relabel names.symm s) (CandidateWideScore.result seg) (8 * area seg) (fun _ => fp scoreWord)

abbrev Masked (seg : Segment) (s : State Word) :=
  CandidateSegmentLogits.Logits seg (relabel names.symm s)

abbrev Weights (seg : Segment) (s : State Word) := Narrow.Weights seg (relabel names.symm s)

abbrev Normalizers (seg : Segment) (s : State Word) := Log.Logarithms seg (relabel names.symm s)

private theorem mask_layout (seg : Segment) :
    CandidateSegmentLogits.MaskChunk seg ++ (Softmax.chunk seg ++ Narrow.chunk seg) =
      slice donorBody (offset seg + 14) 38 := by cases seg <;> rfl

attribute [local irreducible] relabel in
theorem mask (rest : Algebra Word) (seg : Segment) (s : State Word) (scores : RawScores seg s) :
    ∃ t, Trace (backend rest) limits (maskCode seg) s t ∧ Masked seg t ∧ Weights seg t := by
  obtain ⟨a, fill, logits⟩ := CandidateSegmentLogits.mask rest seg (relabel names.symm s) scores
  obtain ⟨b, softmax, probabilities⟩ := Softmax.execute rest seg a logits
  obtain ⟨t, narrow, weights⟩ := Narrow.execute rest seg b probabilities
  have complete := pin (fill.concat (softmax.concat narrow)) (mask_layout seg)
  have transferred : Trace (backend rest) limits (maskCode seg) s (relabel names t) := by
    cases seg
    · exact CandidateTraceSource.MaskFirst.transport (backend rest) s t complete
    · exact CandidateTraceSource.MaskMiddle.transport (backend rest) s t complete
    · exact CandidateTraceSource.MaskLast.transport (backend rest) s t complete
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  refine ⟨relabel names t, transferred, ?_, ?_⟩
  · change CandidateSegmentLogits.Logits seg (relabel names.symm (relabel names t))
    rw [inverse]
    exact keep (softmax.concat narrow) (by cases seg <;> decide +kernel) logits
  · change Narrow.Weights seg (relabel names.symm (relabel names t))
    rw [inverse]
    exact weights

attribute [local irreducible] relabel in
theorem logs (rest : Algebra Word) (seg : Segment) (s : State Word) (logits : Masked seg s) :
    ∃ t, Trace (backend (withLog rest)) limits (logCode seg) s t ∧ Normalizers seg t := by
  obtain ⟨t, ran, normalizers⟩ := Log.execute rest seg (relabel names.symm s) logits
  have transferred : Trace (backend (withLog rest)) limits (logCode seg) s (relabel names t) := by
    cases seg
    · exact CandidateTraceSource.LogFirst.transport (backend (withLog rest)) s t ran
    · exact CandidateTraceSource.LogMiddle.transport (backend (withLog rest)) s t ran
    · exact CandidateTraceSource.LogLast.transport (backend (withLog rest)) s t ran
  refine ⟨relabel names t, transferred, ?_⟩
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  change Log.Logarithms seg (relabel names.symm (relabel names t))
  rw [inverse]
  exact normalizers

#axiomsClean mask
#axiomsClean logs

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedForwardNormalize
