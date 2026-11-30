import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateAttention
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.LogWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model fp witnessRest newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_lseonly_dx
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (normalizers lseCell)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_reuse_dx
open local_mla_fa4_absorb_reuse_dx.CandidateForwardSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

abbrev LogSumExp := local_mla_fa4_absorb_reuse_dx.CandidateAttention.LogSumExp
private abbrev forward := local_mla_fa4_absorb_reuse_dx.CandidateForwardSource.names
private def offset : Sequence → Nat
  | .first => 260
  | .second => 354

def logPort : Sequence → RegionName
  | .first => "candidate_vlogsumexp"
  | .second => "candidate_vlogsumexp_1"

attribute [local irreducible] relabel in
theorem logarithm (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (scores : ForwardProbabilities.Logits seq s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq + 83) 11) s t ∧
      MemoryAs t (logPort seq) 1024 lseCell := by
  let rename := CandidateNormalizerSource.names
  obtain ⟨t, ran, logarithms⟩ := CandidateLogNormalizer.execute rest seq (relabel rename.symm s)
    (source_memory (names := rename) (by cases seq <;> decide +kernel) scores)
  have bound : Trace (backend rest) limits (slice targetBody (offset seq + 83) 11) s (relabel rename t) := by
    cases seq
    · exact CandidateNormalizerSource.First.transport (backend rest) s t ran
    · exact CandidateNormalizerSource.Second.transport (backend rest) s t ran
  exact ⟨relabel rename t, bound, target_memory (names := rename) (by cases seq <;> decide +kernel) logarithms⟩

attribute [local irreducible] relabel in
private theorem join (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s (logPort .first) 1024 lseCell)
    (second : MemoryAs s (logPort .second) 1024 lseCell) :
    ∃ t, Trace (backend rest) limits (slice targetBody 453 5) s t ∧ LogSumExp t := by
  let rename := CandidateLogJoinSource.names
  obtain ⟨t, ran, lse⟩ := normalizers (witnessRest (withKeyWidth (argument rest)))
    (relabel rename.symm s) (source_memory (names := rename) (by decide +kernel) first)
    (source_memory (names := rename) (by decide +kernel) second)
  exact ⟨relabel rename t, CandidateLogJoinSource.Concatenate.transport (backend rest) s t ran,
    target_memory (names := rename) (by decide +kernel) lse⟩


theorem merge (rest : Algebra Word) (s : State Word)
    (left : ForwardValueDots.Result s .first) (right : ForwardValueDots.Result s .second)
    (leftLog : MemoryAs s (logPort .first) 1024 lseCell) (rightLog : MemoryAs s (logPort .second) 1024 lseCell)
    (keyWeights : ForwardHeadValues.HeadWeights s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 448 14) s t ∧ ForwardHeadValues.Output t ∧ LogSumExp t := by
  let M := backend rest
  obtain ⟨c, packed, packedWords⟩ := ForwardHeadValues.concatenate rest (relabel forward.symm s)
    (source_memory (names := forward) (by decide +kernel) left) (source_memory (names := forward) (by decide +kernel) right)
  let d := relabel forward c
  have pack := CandidateForwardSource.JoinValues.transport M s c packed
  obtain ⟨e, joined, logs⟩ := join rest d (keep pack (by decide +kernel) leftLog) (keep pack (by decide +kernel) rightLog)
  have actualPacked : ForwardHeadValues.Packed d := target_memory (names := forward)
    (source := "candidate_vcat_2") (target := "candidate_vcat_2") (by decide +kernel) packedWords
  obtain ⟨f, projected, out⟩ := ForwardHeadValues.project rest (relabel forward.symm e)
    (source_memory (names := forward) (by decide +kernel) (keep joined (by decide +kernel) actualPacked))
    (source_memory (names := forward) (by decide +kernel) (keep (pack.concat joined) (by decide +kernel) keyWeights))
  have final := CandidateForwardSource.Heads.transport M e f projected
  exact ⟨_, pin (pack.concat (joined.concat final)) (by rfl),
    target_memory (names := forward) (by decide +kernel) out, keep final (by decide +kernel) logs⟩
#axiomsClean logarithm
#axiomsClean merge
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.LogWords
