import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.SecondScore
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.UpstreamProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateProbabilityCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateGradientProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateProbability

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_nonabsorb_sink_wgrad
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateProbabilityCasts (Weights)
open CandidateFrontSource (donorBody slice limits names)
open ProjectionBoundary (keep)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000

private abbrev body := local_mla_fa4_nonabsorb_sink_wgrad.Kernels.candidate.surfaceBody

private theorem layout : slice donorBody 341 36 ++ slice donorBody 377 21 = slice donorBody 341 57 := rfl

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_wgrad.Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (a : State Word) (saved : CandidateScores.Ready a)
    (gradient : MemoryAs a "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (slice body 320 96) a t ∧ CandidateProbabilities.Ready t ∧
      MemoryAs t "candidate_vto_copy_28" 196608
        (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0)))) := by
  obtain ⟨oldFirst, executedFirst, firstWords⟩ :=
    local_mla_fa4_nonabsorb_sink_dsink.CandidateNormalization.first.execute
      rest (relabel names.symm a)
      (source_memory (names := names) (by decide +kernel) saved.scores)
      (source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) saved.sink)
  let b := relabel names oldFirst
  have firstRun := CandidateFrontSource.FirstSoftmax.transport (model rest) a oldFirst executedFirst
  have firstProb : MemoryAs b "candidate_vsoftmax" 132096 probabilityCell :=
    target_memory (names := names) (source := "candidate_vsoftmax") (by decide +kernel) firstWords
  obtain ⟨c, castFirst, firstCast⟩ := CandidateProbabilityCasts.first rest b firstProb
  have beforeSecond := firstRun.concat castFirst
  have sinkInSecond := source_memory (names := names) (source := "candidate_vto_copy_18")
    (by decide +kernel) (keep beforeSecond (by decide +kernel) saved.sink)
  obtain ⟨p, secondScores, scores, secondQuery, secondKey⟩ :=
    SecondScore.execute rest (relabel names.symm c)
      (source_memory (names := names) (by decide +kernel) (keep beforeSecond (by decide +kernel) saved.query))
      (source_memory (names := names) (by decide +kernel) (keep beforeSecond (by decide +kernel) saved.keys))
  obtain ⟨oldSecond, executedSecond, secondWords⟩ :=
    local_mla_fa4_nonabsorb_sink_dsink.CandidateNormalization.second.execute rest p scores
      (keep secondScores (by decide +kernel) sinkInSecond)
  have queryAfter := keep executedSecond (by decide +kernel) secondQuery
  have keyAfter := keep executedSecond (by decide +kernel) secondKey
  let d := relabel names oldSecond
  have secondRun := CandidateFrontSource.SecondSoftmax.transport (model rest) c oldSecond
    (pin (secondScores.concat executedSecond) layout)
  have secondProb : MemoryAs d "candidate_vsoftmax_1" 132096 probabilityCell :=
    target_memory (names := names) (source := "candidate_vsoftmax_1") (by decide +kernel) secondWords
  obtain ⟨e, castSecond, secondCast⟩ := CandidateProbabilityCasts.second rest d secondProb
  have shifted := firstRun.concat (castFirst.concat (secondRun.concat castSecond))
  obtain ⟨oldResult, projection, projected⟩ :=
    local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientProjection.execute rest (relabel names.symm e)
      (source_memory (names := names) (by decide +kernel) (keep shifted (by decide +kernel) gradient))
      (source_memory (names := names) (by decide +kernel) (keep shifted (by decide +kernel) saved.outputWeights))
  let t := relabel names oldResult
  have executed := CandidateFrontSource.UpstreamProjection.transport (model rest) e oldResult projection
  have trace := next 320 21 5 firstRun castFirst
  have trace := next 320 26 57 trace secondRun
  have trace := next 320 83 5 trace castSecond
  have trace := next 320 88 8 trace executed
  refine ⟨t, trace, ?_, ?_⟩
  have afterFirst := castFirst.concat (secondRun.concat (castSecond.concat executed))
  have afterFirstCast := secondRun.concat (castSecond.concat executed)
  have afterSecond := castSecond.concat executed
  · exact ⟨keep afterFirst (by decide +kernel) firstProb,
    keep afterSecond (by decide +kernel) secondProb,
    keep afterFirstCast (by decide +kernel) firstCast,
    keep executed (by decide +kernel) secondCast,
    keep (shifted.concat executed) (by decide +kernel) saved.values,
    target_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) projected,
    keep (shifted.concat executed) (by decide +kernel) saved.firstQuery,
    keep afterSecond (by decide +kernel)
      (target_memory (names := names) (source := "candidate_vto_copy_27") (by decide +kernel) queryAfter),
    keep (shifted.concat executed) (by decide +kernel) saved.normalizedKey⟩
  · exact keep (castSecond.concat executed) (by decide +kernel)
      (target_memory (names := names) (source := "candidate_vto_copy_28") (by decide +kernel) keyAfter)

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateProbability
