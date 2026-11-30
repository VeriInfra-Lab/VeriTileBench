import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScorePreparationSource.Upstream
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScorePreparationSource.KeyValue
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScorePreparationSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScorePreparationSource.FirstLog
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScorePreparationSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateScorePreparationSource.SecondLog
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateLogJoinSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateForward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScorePreparationSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

private abbrev backend := CandidatePrefix.backend
private abbrev argument := local_mla_fa4_absorb_dx.CandidateScores.argument
private abbrev machine (rest : Algebra Word) := witnessRest (withKeyWidth (argument rest))

private structure NumericReady (s : State Word) : Prop where
  query : local_mla_fa4_absorb_dx.CandidateScores.Query s
  key : local_mla_fa4_absorb_dx.CandidateScores.Key s
  values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)
  upstream : CandidateProjections.Gradient s
  first : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell
  second : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell

structure Ready (s : State Word) : Prop where
  query : local_mla_fa4_absorb_dx.CandidateScores.Query s
  key : local_mla_fa4_absorb_dx.CandidateScores.Key s
  values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)
  upstream : CandidateProjections.Gradient s
  normalizers : MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))
  saved : local_mla_fa4_absorb_dx.CandidateSavedState.Saved s
  headWeights : CandidatePrelude.HeadWeights s

private abbrev scoreBody :=
  slice donorBody 256 16 ++ (slice donorBody 272 46 ++ (slice donorBody 338 11 ++
    (slice donorBody 349 36 ++ slice donorBody 405 11)))

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
private theorem numeric (rest : Algebra Word) (s : State Word) (input : CandidatePrelude.Ready s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) former scoreBody s t ∧ NumericReady t := by
  obtain ⟨a, projected, upstream, key, values⟩ := CandidateProjections.execute (machine rest) s input gradient
  obtain ⟨b, scoresFirst, firstLogits, query, keys⟩ := local_mla_fa4_absorb_dx.CandidateScores.first rest a key
    (keep projected (by decide +kernel) input.queryHeads)
    (keep projected (by decide +kernel) input.queryRotary) (keep projected (by decide +kernel) input.keyRotary)
  obtain ⟨c, normalizeFirst, first⟩ := CandidateLogNormalizer.execute rest .first b firstLogits
  obtain ⟨d, scoresSecond, secondLogits⟩ := local_mla_fa4_absorb_dx.CandidateScores.second rest c
    (keep normalizeFirst (by decide +kernel) query) (keep normalizeFirst (by decide +kernel) keys)
  obtain ⟨t, normalizeSecond, second⟩ := CandidateLogNormalizer.execute rest .second d secondLogits
  have afterFirst := normalizeFirst.concat (scoresSecond.concat normalizeSecond)
  have afterProjection := scoresFirst.concat afterFirst
  exact ⟨t, projected.concat afterProjection, ⟨keep afterFirst (by decide +kernel) query,
    keep afterFirst (by decide +kernel) keys, keep afterProjection (by decide +kernel) values,
    keep afterProjection (by decide +kernel) upstream,
    keep (scoresSecond.concat normalizeSecond) (by decide +kernel) first, second⟩⟩

private theorem projected_layout (p : List ComputeStmt) (offset : Nat) :
    slice p offset 8 ++ slice p (offset+8) 8 = slice p offset 16 := by
  unfold slice
  rw [← List.drop_drop (i := 8) (j := offset), ← List.take_add]

private theorem layout :
    slice targetBody 435 16 ++ (slice targetBody 451 46 ++ (slice targetBody 497 11 ++
      (slice targetBody 508 36 ++ slice targetBody 544 11))) = slice targetBody 435 120 := rfl

private theorem source_inputs {s : State Word} (known : CandidatePrelude.Ready s) :
    CandidatePrelude.Ready (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) known.queryHeads,
    source_memory (names := names) (by decide +kernel) known.queryRotary,
    source_memory (names := names) (by decide +kernel) known.latentKey,
    source_memory (names := names) (by decide +kernel) known.rawKey,
    source_memory (names := names) (by decide +kernel) known.keyRotary,
    source_memory (names := names) (by decide +kernel) known.keyWeight,
    source_memory (names := names) (by decide +kernel) known.outputWeight⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem score_run (rest : Algebra Word) (s : State Word) (input : CandidatePrelude.Ready s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 435 120) s t ∧ NumericReady t := by
  let M := backend rest
  obtain ⟨t, ran, words⟩ := numeric rest (relabel names.symm s) (source_inputs input)
    (source_memory (names := names) (by decide +kernel) gradient)
  have projected : ProgramCorrespondence names (slice donorBody 256 16) (slice targetBody 435 16) := by
    rw [← projected_layout donorBody 256, ← projected_layout targetBody 435]
    exact join CandidateScorePreparationSource.Upstream.correspondence CandidateScorePreparationSource.KeyValue.correspondence
  have binding : ProgramCorrespondence names scoreBody (slice targetBody 435 120) := by
    rw [← layout]
    exact join projected (join CandidateScorePreparationSource.First.correspondence
      (join CandidateScorePreparationSource.FirstLog.correspondence
        (join CandidateScorePreparationSource.Second.correspondence CandidateScorePreparationSource.SecondLog.correspondence)))
  have projectBounds : Transfers M former (sourceBounds names limits) (slice donorBody 256 16) := by
    rw [← projected_layout donorBody 256]
    exact append (CandidateScorePreparationSource.Upstream.bounded M) (CandidateScorePreparationSource.KeyValue.bounded M)
  have caps : Transfers M former (sourceBounds names limits) scoreBody :=
    append projectBounds (append (CandidateScorePreparationSource.First.bounded M)
      (append (CandidateScorePreparationSource.FirstLog.bounded M)
        (append (CandidateScorePreparationSource.Second.bounded M) (CandidateScorePreparationSource.SecondLog.bounded M))))
  exact ⟨relabel names t, transfer M _ _ s t binding caps ran,
    ⟨target_memory (names := names) (by decide +kernel) words.query,
      target_memory (names := names) (by decide +kernel) words.key,
      target_memory (names := names) (by decide +kernel) words.values,
      target_memory (names := names) (by decide +kernel) words.upstream,
      target_memory (names := names) (by decide +kernel) words.first,
      target_memory (names := names) (by decide +kernel) words.second⟩⟩

attribute [local irreducible] Kernels.candidate relabel in
private theorem join_logs (rest : Algebra Word) (s : State Word) (known : NumericReady s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 555 5) s t ∧
      MemoryAs t "candidate_vcat_6" 2048 (fun i => lseCell (i / 8)) := by
  let rename := CandidateLogJoinSource.names
  obtain ⟨t, ran, lse⟩ := local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs.normalizers
    (machine rest) (relabel rename.symm s)
    (source_memory (names := rename) (by decide +kernel) known.first)
    (source_memory (names := rename) (by decide +kernel) known.second)
  exact ⟨relabel rename t, CandidateLogJoinSource.Join.transport (backend rest) s t ran,
    target_memory (names := rename) (by decide +kernel) lse⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : CandidateProjections.InputGradient s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 560) s t ∧ Ready t := by
  obtain ⟨p, first, ready⟩ := CandidatePrefix.execute rest s input
  obtain ⟨a, ran, words⟩ := score_run rest p ready.operands (keep first (by decide +kernel) gradient)
  obtain ⟨t, joined, lse⟩ := join_logs rest a words
  have throughScores := concatenate_prefix (body := targetBody) (offset := 435) (count := 120) first ran
  have finish := ran.concat joined
  have saved := ready.saved
  exact ⟨t, concatenate_prefix (body := targetBody) (offset := 555) (count := 5) throughScores joined,
    ⟨keep joined (by decide +kernel) words.query, keep joined (by decide +kernel) words.key,
      keep joined (by decide +kernel) words.values, keep joined (by decide +kernel) words.upstream, lse,
      ⟨keep finish (by decide +kernel) saved.queryInput, keep finish (by decide +kernel) saved.queryNorm,
        keep finish (by decide +kernel) saved.keyInput, keep finish (by decide +kernel) saved.keyNorm,
        keep finish (by decide +kernel) saved.queryGain, keep finish (by decide +kernel) saved.keyGain,
        keep finish (by decide +kernel) saved.queryWeight, keep finish (by decide +kernel) saved.queryHeads,
        keep finish (by decide +kernel) saved.keyWeight⟩,
      keep finish (by decide +kernel) ready.operands.keyWeight⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateScores
