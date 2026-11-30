import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSavedSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSavedSource.RawKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateSavedSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateSaved

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model initialLatent witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateSavedSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 18000000

abbrev fields (s : State Word) := CandidateSavedState.Saved (relabel names.symm s)
private abbrev forward := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private theorem model_agreement (rest : Algebra Word) : backend rest = arithmetic (withLog rest) := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums (withLog rest)) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth (withLog rest))

private theorem source : forward.take 80 = targetBody.take 80 := rfl
private theorem raw_source : slice forward 137 8 = slice donorBody 137 8 := rfl
private theorem body_cut : targetBody.take 80 ++ slice targetBody 80 101 = targetBody.take 181 := rfl
private theorem sink_cut : slice targetBody 80 10 ++ slice targetBody 90 91 = slice targetBody 80 101 := rfl
private theorem query_cut : slice targetBody 90 34 ++ slice targetBody 124 57 = slice targetBody 90 91 := rfl
private theorem prepare_key_cut : slice targetBody 124 23 ++ slice targetBody 147 34 = slice targetBody 124 57 := rfl
private theorem raw_key_cut : slice targetBody 147 8 ++ slice targetBody 155 26 = slice targetBody 147 34 := rfl

private theorem after_known {M : Algebra Word} {s a t : State Word} {before after : List ComputeStmt}
    (first : run M before s = some a) (whole : Trace M limits (before ++ after) s t) :
    Trace M limits after a t := by
  have ran := whole.ran
  rw [run_append, first, Option.bind_some] at ran
  exact ⟨ran, ((Safety.traceSafeList_append M limits before after s).mp whole.safe).2 a first⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem read (rest : Algebra Word) (s t : State Word) (inputs : Inputs s)
    (complete : Trace (backend rest) limits (targetBody.take 181) s t) :
    fields t ∧ CandidatePrelude.HeadWeights t := by
  let M := backend rest
  let engine := witnessRest (withKeyWidth (argument rest))
  obtain ⟨p, initial, data⟩ := ProjectionCandidate.execute (withKeyWidth (argument rest)) s inputs
  have first : run M (targetBody.take 80) s = some p := source ▸ initial.ran
  have after80 := after_known first (pin complete body_cut.symm)
  obtain ⟨a, withSink, after90⟩ := split (pin after80 sink_cut.symm)
  obtain ⟨q, queryNumeric, queryWords, queryNorm⟩ := CandidateQuerySaved.execute (withLog rest)
    (relabel names.symm a)
    (source_memory (names := names) (by decide +kernel) (keep withSink (by decide +kernel) data.tokens))
    (source_memory (names := names) (by decide +kernel) (keep withSink (by decide +kernel) data.queryWeight))
  have queryRun : Trace M former (slice donorBody 80 34) (relabel names.symm a) q := by
    change Trace (backend rest) former (slice donorBody 80 34) (relabel names.symm a) q
    rw [model_agreement rest]
    exact queryNumeric
  have queried := CandidateSavedSource.Query.transport M a q queryRun
  have afterQuery := after_known queried.ran (pin after90 query_cut.symm)
  obtain ⟨k, axes, afterAxes⟩ := split (pin afterQuery prepare_key_cut.symm)
  have between := withSink.concat (queried.concat axes)
  have oldWeights : MemoryAs (relabel names.symm k) "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    have mapped := source_memory (names := names) (source := "candidate_vto_copy_3")
      (by decide +kernel) (keep between (by decide +kernel) data.keyWeight)
    intro i inside
    have word := mapped i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using word
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using word
  obtain ⟨v, rawRun, _, raw⟩ := VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection.executeWordsCandidate26 engine former
    (relabel names.symm k)
    (source_memory (names := names) (by decide +kernel) (keep between (by decide +kernel) data.tokens))
    oldWeights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dot := CandidateSavedSource.RawKey.transport M k v (pin rawRun raw_source)
  let w := relabel names v
  have afterRaw := after_known dot.ran (pin afterAxes raw_key_cut.symm)
  have roundtrip : relabel names.symm w = v := relabel_inverse names.symm v
  obtain ⟨x, keyNumeric, keyWords, keyNorm⟩ := CandidateKeySaved.execute (withLog rest)
    (relabel names.symm w) (roundtrip ▸ raw)
  have keyRun : Trace M former (slice donorBody 145 26) (relabel names.symm w) x := by
    change Trace (backend rest) former (slice donorBody 145 26) (relabel names.symm w) x
    rw [model_agreement rest]
    exact keyNumeric
  have keyed := CandidateSavedSource.Key.transport M w x keyRun
  have done : relabel names x = t := Option.some.inj (keyed.ran.symm.trans afterRaw.ran)
  have qWords := keep afterQuery (by decide +kernel) (target_memory (names := names) rfl queryWords)
  have qNorm := keep afterQuery (by decide +kernel) (target_memory (names := names) rfl queryNorm)
  have keyAtEnd := done ▸ target_memory (names := names) (target := names.regions "candidate_vto_copy_18") rfl keyWords
  have normAtEnd := done ▸ target_memory (names := names) (target := names.regions "candidate_vrsqrt_1") rfl keyNorm
  refine ⟨⟨source_memory (names := names) rfl qWords, source_memory (names := names) rfl qNorm,
    source_memory (names := names) rfl keyAtEnd, source_memory (names := names) rfl normAtEnd,
    source_memory (names := names) (by decide +kernel) (keep after80 (by decide +kernel) data.queryGain),
    source_memory (names := names) (by decide +kernel) (keep after80 (by decide +kernel) data.keyGain),
    source_memory (names := names) (by decide +kernel) (keep after80 (by decide +kernel) data.queryWeight),
    source_memory (names := names) (by decide +kernel) (keep after80 (by decide +kernel) data.queryHeads),
    source_memory (names := names) (by decide +kernel) (keep after80 (by decide +kernel) data.keyWeight)⟩, ?_⟩
  exact keep after80 (by decide +kernel) data.keyHeads

#axiomsClean read
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateSaved
