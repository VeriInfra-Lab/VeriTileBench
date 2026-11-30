import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateScoreSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateScoreSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateScoreSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.CandidateScoreSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateForward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateProjections (keep)
open local_mla_fa4_absorb_dx.CandidateForward (HeadState)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateScoreSource (donorBody targetBody slice former limits names transfer)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000

private abbrev body := donorBody
private abbrev backend := CandidateScores.backend
private abbrev machine (rest : Algebra Word) :=
  witnessRest (withKeyWidth (CandidateScores.argument rest))
private abbrev packedValues (s : State Word) := MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)

structure Ready (s : State Word) : Prop where
  query : CandidateScores.Query s
  key : CandidateScores.Key s
  upstream : CandidateProjections.Gradient s
  values : packedValues s
  joinedValues : MemoryAs s "candidate_vcat_5" 262144 (fun _ => bf plus16)
  normalizers : MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))
  latentKey : MemoryAs s "candidate_vto_copy_20" 131072
    (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

private structure Attention (s : State Word) : Prop where
  query : CandidateScores.Query s
  key : CandidateScores.Key s
  upstream : CandidateProjections.Gradient s
  values : packedValues s
  joinedValues : MemoryAs s "candidate_vcat_5" 262144 (fun _ => bf plus16)
  normalizers : MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))

private theorem first_layout :
    slice body 272 46 ++ (slice body 318 11 ++ (slice body 329 5 ++
      (slice body 334 4 ++ slice body 338 11))) = slice body 272 77 := rfl

private theorem second_layout :
    slice body 349 36 ++ (slice body 385 11 ++ (slice body 396 5 ++
      (slice body 401 4 ++ slice body 405 11))) = slice body 349 67 := rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem first (rest : Algebra Word) (s : State Word) (ready : CandidatePrelude.Ready s)
    (keys : CandidateProjections.KeyWords s) (values : packedValues s) :
    ∃ t, Trace (backend rest) former (slice body 272 77) s t ∧ HeadState t := by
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

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem second (rest : Algebra Word) (s : State Word) (ready : HeadState s) (values : packedValues s) :
    ∃ t, Trace (backend rest) former (slice body 349 67) s t ∧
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
    slice local_mla_fa4_absorb_dx.CandidateScoreSource.donor 446 5 ++ slice local_mla_fa4_absorb_dx.CandidateScoreSource.donor 451 5 =
      slice local_mla_fa4_absorb_dx.CandidateScoreSource.donor 446 10 := rfl

attribute [local irreducible] relabel in
private theorem join (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vbmm_7" 131072 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vbmm_9" 131072 (fun _ => bf plus16))
    (leftLse : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell)
    (rightLse : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell) :
    ∃ t, Trace (backend rest) former (slice body 416 10) s t ∧
      MemoryAs t "candidate_vcat_5" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_6" 2048 (fun i => lseCell (i / 8)) := by
  let rename := local_mla_fa4_absorb_dx.CandidateScoreSource.Joined.names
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
  exact ⟨relabel rename t, local_mla_fa4_absorb_dx.CandidateScoreSource.Joined.transfer (backend rest) s t (pin (values.concat normalized) join_layout),
    target_memory (names := rename) (source := "candidate_vcat_9") (target := "candidate_vcat_5") (by decide +kernel) valuesAfter,
    target_memory (names := rename) (source := "candidate_vcat_10") (target := "candidate_vcat_6") (by decide +kernel) normalizers⟩

private theorem layout (p : List ComputeStmt) :
    slice p 256 16 ++ (slice p 272 77 ++ (slice p 349 67 ++ slice p 416 10)) = slice p 256 170 := by
  unfold slice
  rw [← List.drop_drop (i := 67) (j := 349), ← List.take_add,
    ← List.drop_drop (i := 77) (j := 272), ← List.take_add,
    ← List.drop_drop (i := 16) (j := 256), ← List.take_add]

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem attention (rest : Algebra Word) (s : State Word) (ready : CandidatePrelude.Ready s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) former (slice body 256 170) s t ∧ Attention t := by
  obtain ⟨b, projections, upstream, keys, valueWords⟩ :=
    CandidateProjections.execute (machine rest) s ready gradient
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
  have afterFirst := secondRun.concat joined
  have afterProjection := firstRun.concat afterFirst
  exact ⟨t, pin (projections.concat afterProjection) (layout body),
    ⟨keep afterFirst (by decide +kernel) heads.query, keep afterFirst (by decide +kernel) heads.key,
      keep afterProjection (by decide +kernel) upstream, keep afterProjection (by decide +kernel) v, combined, lse⟩⟩

private theorem rotary_at_source {s : State Word} (ready : CandidateRotary.Ready s) :
    CandidatePrelude.Ready (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) ready.queryHeads,
    source_memory (names := names) (by decide +kernel) ready.queryRotary,
    source_memory (names := names) (by decide +kernel) ready.latentKey,
    source_memory (names := names) (by decide +kernel) ready.rawKey,
    source_memory (names := names) (by decide +kernel) ready.keyRotary,
    source_memory (names := names) (by decide +kernel) ready.keyWeight,
    source_memory (names := names) (by decide +kernel) ready.outputWeight⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 426) s t ∧ Ready t := by
  let M := backend rest
  obtain ⟨a, rotary, ready⟩ := CandidateRotary.execute rest s inputs
  have upstream := local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep rotary (by decide +kernel) gradient
  obtain ⟨b, numerical, found⟩ := attention rest (relabel names.symm a) (rotary_at_source ready)
    (source_memory (names := names) (by decide +kernel) upstream)
  have bindings := CandidateScoreSource.join CandidateScoreSource.Projection.correspondence
    (CandidateScoreSource.join CandidateScoreSource.First.correspondence
      (CandidateScoreSource.join CandidateScoreSource.Second.correspondence CandidateScoreSource.Join.correspondence))
  have caps := append (CandidateScoreSource.Projection.bounded M) (append (CandidateScoreSource.First.bounded M)
    (append (CandidateScoreSource.Second.bounded M) (CandidateScoreSource.Join.bounded M)))
  have attended := transfer M _ _ a b (layout donorBody ▸ layout targetBody ▸ bindings)
    (layout donorBody ▸ caps) numerical
  exact ⟨relabel names b, concatenate_prefix (body := targetBody) (offset := 256) (count := 170) rotary attended,
    ⟨target_memory (names := names) (by decide +kernel) found.query,
      target_memory (names := names) (by decide +kernel) found.key,
      target_memory (names := names) (by decide +kernel) found.upstream,
      target_memory (names := names) (by decide +kernel) found.values,
      target_memory (names := names) (by decide +kernel) found.joinedValues,
      target_memory (names := names) (by decide +kernel) found.normalizers,
      local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary.keep attended (by decide +kernel) ready.latentKey⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.CandidateForward
