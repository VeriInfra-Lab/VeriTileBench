import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateSecondGradientSource.Join

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateBackward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateSecondGradientSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 13000000

private abbrev Joined := local_mla_fa4_absorb_dx.CandidateBackward.Joined
private abbrev Saved := local_mla_fa4_absorb_dx.CandidateSavedState.Saved
private abbrev Ready := CandidateInputAdjoint.Ready
private abbrev HeadWeights := CandidatePrelude.HeadWeights

private theorem donor_layout :
    slice donorBody 672 5 ++ (slice donorBody 677 5 ++ slice donorBody 682 5) = slice donorBody 672 15 := rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem numeric_join (rest : Algebra Word) (s : State Word) (first : Ready .first s) (second : Ready .second s) :
    ∃ t, Trace (backend rest) former (slice donorBody 672 15) s t ∧ Joined t := by
  obtain ⟨a, queries, q⟩ := CandidateGradientJoin.execute rest .query s first.query second.query
  obtain ⟨b, keys, k⟩ := CandidateGradientJoin.execute rest .key a
    (keep queries (by decide +kernel) first.key) (keep queries (by decide +kernel) second.key)
  have firstTwo := queries.concat keys
  obtain ⟨t, values, v⟩ := CandidateGradientJoin.execute rest .value b
    (keep firstTwo (by decide +kernel) first.value) (keep firstTwo (by decide +kernel) second.value)
  exact ⟨t, pin (queries.concat (keys.concat values)) donor_layout,
    ⟨keep (keys.concat values) (by decide +kernel) q, keep values (by decide +kernel) k, v⟩⟩

private theorem source_rows {seq} {s : State Word} (input : Ready seq s) :
    Ready seq (relabel names.symm s) :=
  ⟨source_memory (names := names) (by cases seq <;> decide +kernel) input.query,
   source_memory (names := names) (by cases seq <;> decide +kernel) input.key,
   source_memory (names := names) (by cases seq <;> decide +kernel) input.value⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem join (rest : Algebra Word) (s : State Word) (first : Ready .first s) (second : Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 806 15) s t ∧ Joined t := by
  obtain ⟨t, ran, heads⟩ := numeric_join rest (relabel names.symm s) (source_rows first) (source_rows second)
  exact ⟨relabel names t, CandidateSecondGradientSource.Join.transport (backend rest) s t ran,
    ⟨target_memory (names := names) (by decide +kernel) heads.query,
      target_memory (names := names) (by decide +kernel) heads.key,
      target_memory (names := names) (by decide +kernel) heads.value⟩⟩

private theorem layout :
    slice targetBody 560 123 ++ (slice targetBody 683 123 ++ slice targetBody 806 15) =
      slice targetBody 560 261 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (forward : CandidateScores.Ready s)
    (headOutput : MemoryAs s "candidate_vbmm_3" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 560 261) s t ∧ Joined t ∧ Saved t ∧ HeadWeights t := by
  have logs := CandidateGradientNormalizeWords.normalizers s forward.normalizers
  have input : CandidateCasts.Ready s :=
    ⟨forward.query, forward.key, forward.values, forward.upstream, headOutput⟩
  obtain ⟨a, first, firstReady⟩ := CandidateAdjoints.execute rest .first s input logs
  have again : CandidateCasts.Ready a :=
    ⟨keep first (by decide +kernel) input.query, keep first (by decide +kernel) input.key,
      keep first (by decide +kernel) input.values, keep first (by decide +kernel) input.upstream,
      keep first (by decide +kernel) headOutput⟩
  obtain ⟨b, second, secondReady⟩ := CandidateAdjoints.execute rest .second a again (keep first (by decide +kernel) logs)
  have prior : Ready .first b :=
    ⟨keep second (by decide +kernel) firstReady.query,
      keep second (by decide +kernel) firstReady.key, keep second (by decide +kernel) firstReady.value⟩
  obtain ⟨t, joined, result⟩ := join rest b prior secondReady
  have ran := pin (first.concat (second.concat joined)) layout
  let saved := forward.saved
  exact ⟨t, ran, result,
    ⟨keep ran (by decide +kernel) saved.queryInput, keep ran (by decide +kernel) saved.queryNorm,
      keep ran (by decide +kernel) saved.keyInput, keep ran (by decide +kernel) saved.keyNorm,
      keep ran (by decide +kernel) saved.queryGain, keep ran (by decide +kernel) saved.keyGain,
      keep ran (by decide +kernel) saved.queryWeight, keep ran (by decide +kernel) saved.queryHeads,
      keep ran (by decide +kernel) saved.keyWeight⟩,
    keep ran (by decide +kernel) forward.headWeights⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateBackward
