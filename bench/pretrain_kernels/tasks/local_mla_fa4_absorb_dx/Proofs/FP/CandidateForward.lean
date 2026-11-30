import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateValueDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateLogNormalizer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateProjections (keep)
open CandidateScoreSource (body slice limits)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 8400000

private abbrev backend := CandidateScores.backend
private abbrev machine (rest : Algebra Word) :=
  witnessRest (withKeyWidth (CandidateScores.argument rest))
private abbrev packedValues (s : State Word) := MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)

structure HeadState (s : State Word) : Prop where
  query : CandidateScores.Query s
  key : CandidateScores.Key s
  firstValues : MemoryAs s "candidate_vbmm_7" 131072 (fun _ => bf plus16)
  firstNormalizer : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell

structure Ready (s : State Word) : Prop where
  query : CandidateScores.Query s
  key : CandidateScores.Key s
  upstream : CandidateProjections.Gradient s
  values : packedValues s
  joinedValues : MemoryAs s "candidate_vcat_5" 262144 (fun _ => bf plus16)
  normalizers : MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))
  saved : CandidateSavedState.Saved s
  headWeights : CandidatePrelude.HeadWeights s

private theorem first_layout :
    slice body 272 46 ++ (slice body 318 11 ++ (slice body 329 5 ++
      (slice body 334 4 ++ slice body 338 11))) = slice body 272 77 := rfl

private theorem second_layout :
    slice body 349 36 ++ (slice body 385 11 ++ (slice body 396 5 ++
      (slice body 401 4 ++ slice body 405 11))) = slice body 349 67 := rfl

attribute [local irreducible] Kernels.candidate in
private theorem first (rest : Algebra Word) (s : State Word) (ready : CandidatePrelude.Ready s)
    (keys : CandidateProjections.KeyWords s) (values : packedValues s) :
    ∃ t, Trace (backend rest) limits (slice body 272 77) s t ∧ HeadState t := by
  obtain ⟨a, scores, logits, query, key⟩ := CandidateScores.first rest s keys
    ready.queryHeads ready.queryRotary ready.keyRotary
  obtain ⟨b, softmax, probabilities⟩ := CandidateNormalization.execute rest a .first logits
  obtain ⟨c, narrowed, weights⟩ := CandidateValueCast.execute rest b .first probabilities
  have beforeDot := scores.concat (softmax.concat narrowed)
  obtain ⟨d, dotted, output⟩ := CandidateValueDot.First.execute rest c weights
    (keep beforeDot (by decide +kernel) values)
  have kept := softmax.concat (narrowed.concat dotted)
  obtain ⟨t, normalized, sums⟩ := CandidateLogNormalizer.execute rest .first d
    (keep kept (by decide +kernel) logits)
  have tail := kept.concat normalized
  exact ⟨t, pin (scores.concat (softmax.concat (narrowed.concat (dotted.concat normalized)))) first_layout,
    ⟨keep tail (by decide +kernel) query, keep tail (by decide +kernel) key,
      keep normalized (by decide +kernel) output, sums⟩⟩

attribute [local irreducible] Kernels.candidate in
private theorem second (rest : Algebra Word) (s : State Word) (ready : HeadState s) (values : packedValues s) :
    ∃ t, Trace (backend rest) limits (slice body 349 67) s t ∧
      MemoryAs t "candidate_vbmm_9" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vlogsumexp_3" 1024 lseCell := by
  obtain ⟨a, scores, logits⟩ := CandidateScores.second rest s ready.query ready.key
  obtain ⟨b, softmax, probabilities⟩ := CandidateNormalization.execute rest a .second logits
  obtain ⟨c, narrowed, weights⟩ := CandidateValueCast.execute rest b .second probabilities
  have beforeDot := scores.concat (softmax.concat narrowed)
  obtain ⟨d, dotted, output⟩ := CandidateValueDot.Second.execute rest c weights
    (keep beforeDot (by decide +kernel) values)
  obtain ⟨t, normalized, sums⟩ := CandidateLogNormalizer.execute rest .second d
    (keep (softmax.concat (narrowed.concat dotted)) (by decide +kernel) logits)
  exact ⟨t, pin (scores.concat (softmax.concat (narrowed.concat (dotted.concat normalized)))) second_layout,
    keep normalized (by decide +kernel) output, sums⟩

private theorem join_layout :
    slice CandidateScoreSource.donor 446 5 ++ slice CandidateScoreSource.donor 451 5 =
      slice CandidateScoreSource.donor 446 10 := rfl

attribute [local irreducible] relabel in
private theorem join (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vbmm_7" 131072 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vbmm_9" 131072 (fun _ => bf plus16))
    (leftLse : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell)
    (rightLse : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell) :
    ∃ t, Trace (backend rest) limits (slice body 416 10) s t ∧
      MemoryAs t "candidate_vcat_5" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_6" 2048 (fun i => lseCell (i / 8)) := by
  let rename := CandidateScoreSource.Joined.names
  let seed := relabel rename.symm s
  obtain ⟨a, values, words⟩ := local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs.values (machine rest) seed
    (source_memory (names := rename) (source := "candidate_vbmm_7") (target := "candidate_vbmm_7") (by decide +kernel) left)
    (source_memory (names := rename) (source := "candidate_vbmm_9") (target := "candidate_vbmm_9") (by decide +kernel) right)
  have leftAfter : MemoryAs a "candidate_vlogsumexp_2" 1024 lseCell := fun i live =>
    (preserved (backend rest) _ i _ (by decide +kernel) seed a values.ran).trans
      (source_memory (names := rename) (source := "candidate_vlogsumexp_2") (target := "candidate_vlogsumexp_2")
        (by decide +kernel) leftLse i live)
  have rightAfter : MemoryAs a "candidate_vlogsumexp_3" 1024 lseCell := fun i live =>
    (preserved (backend rest) _ i _ (by decide +kernel) seed a values.ran).trans
      (source_memory (names := rename) (source := "candidate_vlogsumexp_3") (target := "candidate_vlogsumexp_3")
        (by decide +kernel) rightLse i live)
  obtain ⟨t, normalized, normalizers⟩ := local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs.normalizers
    (machine rest) a leftAfter rightAfter
  have valuesAfter : MemoryAs t "candidate_vcat_9" 262144 (fun _ => bf plus16) := fun i live =>
    (preserved (backend rest) _ i _ (by decide +kernel) a t normalized.ran).trans (words i live)
  exact ⟨relabel rename t, CandidateScoreSource.Joined.transfer (backend rest) s t (pin (values.concat normalized) join_layout),
    target_memory (names := rename) (source := "candidate_vcat_9") (target := "candidate_vcat_5") (by decide +kernel) valuesAfter,
    target_memory (names := rename) (source := "candidate_vcat_10") (target := "candidate_vcat_6") (by decide +kernel) normalizers⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (inputs : Inputs s) (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits (body.take 426) s t ∧ Ready t := by
  obtain ⟨a, preparation, ready⟩ := CandidatePrelude.execute (CandidateScores.argument rest) s inputs
  have saved := CandidateSaved.retain rest s a inputs preparation ready
  obtain ⟨b, projections, upstream, keys, valueWords⟩ := CandidateProjections.execute (machine rest) a ready
    (keep preparation (by decide +kernel) gradient)
  have inputsAfter : CandidatePrelude.Ready b :=
    ⟨keep projections (by decide +kernel) ready.queryHeads, keep projections (by decide +kernel) ready.queryRotary,
      keep projections (by decide +kernel) ready.latentKey, keep projections (by decide +kernel) ready.rawKey,
      keep projections (by decide +kernel) ready.keyRotary,
      keep projections (by decide +kernel) ready.keyWeight, keep projections (by decide +kernel) ready.outputWeight⟩
  have v : packedValues b := valueWords
  obtain ⟨c, firstRun, heads⟩ := first rest b inputsAfter keys v
  obtain ⟨d, secondRun, seconds, lseSecond⟩ := second rest c heads (keep firstRun (by decide +kernel) v)
  obtain ⟨t, joined, combined, lse⟩ := join rest d
    (keep secondRun (by decide +kernel) heads.firstValues) seconds
    (keep secondRun (by decide +kernel) heads.firstNormalizer) lseSecond
  have throughProjection := concatenate_prefix (body := body) (offset := 256) (count := 16) preparation projections
  have throughFirst := concatenate_prefix (body := body) (offset := 272) (count := 77) throughProjection firstRun
  have throughSecond := concatenate_prefix (body := body) (offset := 349) (count := 67) throughFirst secondRun
  have afterFirst := secondRun.concat joined
  have afterProjection := firstRun.concat afterFirst
  have afterPreparation := projections.concat afterProjection
  exact ⟨t, concatenate_prefix (body := body) (offset := 416) (count := 10) throughSecond joined,
    ⟨keep afterFirst (by decide +kernel) heads.query, keep afterFirst (by decide +kernel) heads.key,
      keep afterProjection (by decide +kernel) upstream, keep afterProjection (by decide +kernel) v, combined, lse,
      ⟨keep afterPreparation (by decide +kernel) saved.queryInput, keep afterPreparation (by decide +kernel) saved.queryNorm,
        keep afterPreparation (by decide +kernel) saved.keyInput, keep afterPreparation (by decide +kernel) saved.keyNorm,
        keep afterPreparation (by decide +kernel) saved.queryGain, keep afterPreparation (by decide +kernel) saved.keyGain,
        keep afterPreparation (by decide +kernel) saved.queryWeight, keep afterPreparation (by decide +kernel) saved.queryHeads,
        keep afterPreparation (by decide +kernel) saved.keyWeight⟩,
      keep afterPreparation (by decide +kernel) ready.keyWeight⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateForward
