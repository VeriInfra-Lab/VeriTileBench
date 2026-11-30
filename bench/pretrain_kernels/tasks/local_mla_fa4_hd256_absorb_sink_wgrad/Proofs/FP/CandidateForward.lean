import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateProjections

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest headLane)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_dsink
open CandidateLogSumExp (backend)
open CandidateJoinedOutputs (lseCell)
open CandidateAttentionSource (names)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000

private abbrev limits := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev surface := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth (withLog rest))

private abbrev primitive (rest : Algebra Word) := witnessRest (literalRest (cfg rest))

private abbrev sink (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16)

private abbrev slice (offset count : Nat) := (surface.drop offset).take count

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {region : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids region) = Bool.true)
    (before : MemoryAs s region n words) : MemoryAs t region n words :=
  fun i live => (preserved M region i code frame s t ran.ran).trans (before i live)

private theorem checked_frame {code : List ComputeStmt} {ports : List RegionName}
    (checked : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (present : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp checked r present

private theorem head_source : slice 282 20 ++ slice 302 26 = slice 282 46 := rfl

private theorem first_source :
    slice 282 46 ++ (slice 328 21 ++ (slice 349 9 ++ slice 358 11)) = slice 282 87 := rfl

private theorem first_score_frame : (slice 282 46).all (avoids "candidate_vto_copy_18") = Bool.true :=
  by decide +kernel

private theorem first_normalization_frame :
    (slice 282 46 ++ slice 328 21).all (avoids "candidate_vbmm_5") = Bool.true :=
  by decide +kernel

private theorem first_value_frame : (slice 349 9).all (avoids "candidate_vcat_7") = Bool.true :=
  by decide +kernel

private theorem first_head_frames :
    (["candidate_vcat_5", "candidate_vcat_6"] : List RegionName).all
      (fun r => (slice 328 21 ++ (slice 349 9 ++ slice 358 11)).all (avoids r)) = Bool.true :=
  by decide +kernel

private theorem first_lse_frame : (slice 358 11).all (avoids "candidate_vbmm_7") = Bool.true :=
  by decide +kernel

private structure FirstOutput (s : State Word) : Prop where
  query : CandidateScoreHeads.Query s
  key : CandidateScoreHeads.Key s
  values : MemoryAs s "candidate_vbmm_7" 262144 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate in
private theorem first_sequence (rest : Algebra Word) (s : State Word) (input : CandidateExecutionPrefix.Ready s) :
    ∃ t, Trace (backend rest) limits (slice 282 87) s t ∧ FirstOutput t := by
  obtain ⟨packed, heads, q, k, wideQ, wideK⟩ := CandidateScoreHeads.execute (cfg rest) s input
  obtain ⟨a, firstScore, scores⟩ := CandidateScores.first (cfg rest) packed wideQ wideK
  have scoreRun : Trace (backend rest) limits (slice 282 46) s a :=
    pin (heads.concat firstScore) head_source
  have query := keep firstScore (by decide +kernel) q
  have key := keep firstScore (by decide +kernel) k
  obtain ⟨b, normRun, probabilities, logits⟩ := CandidatePackedLogits.first (cfg rest) a scores
    (keep scoreRun first_score_frame input.sink)
  have normPrefix := scoreRun.concat normRun
  obtain ⟨c, valueRun, value⟩ := CandidateValueExecution.first (cfg rest) b probabilities
    (keep normPrefix first_normalization_frame (fun i live => input.value i live))
  obtain ⟨t, lseRun, lse⟩ := CandidateLogSumExp.execute rest .first c
    (keep valueRun first_value_frame logits)
  have throughValues : Trace (backend rest) limits (slice 328 21 ++ (slice 349 9 ++ slice 358 11)) a t :=
    normRun.concat (valueRun.concat lseRun)
  exact ⟨t, pin (scoreRun.concat throughValues) first_source,
    ⟨keep throughValues (checked_frame first_head_frames (by decide)) query,
      keep throughValues (checked_frame first_head_frames (by decide)) key,
      keep lseRun first_lse_frame value, lse⟩⟩

private theorem second_source :
    slice 369 36 ++ (slice 405 21 ++ (slice 426 9 ++ slice 435 11)) = slice 369 77 := rfl

private theorem second_score_frame : (slice 369 36).all (avoids "candidate_vto_copy_18") = Bool.true :=
  by decide +kernel

private theorem second_normalization_frame :
    (slice 369 36 ++ slice 405 21).all (avoids "candidate_vbmm_5") = Bool.true :=
  by decide +kernel

private theorem second_value_frame : (slice 426 9).all (avoids "candidate_vcat_8") = Bool.true :=
  by decide +kernel

private theorem second_lse_frame : (slice 435 11).all (avoids "candidate_vbmm_9") = Bool.true :=
  by decide +kernel

private structure SecondOutput (s : State Word) : Prop where
  values : MemoryAs s "candidate_vbmm_9" 262144 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate in
private theorem second_sequence (rest : Algebra Word) (s : State Word) (input : FirstOutput s)
    (sinkInput : sink s) (valueInput : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice 369 77) s t ∧ SecondOutput t := by
  obtain ⟨a, scoreRun, scores⟩ := CandidateScores.second (cfg rest) s input.query input.key
  obtain ⟨b, normRun, probabilities, logits⟩ := CandidatePackedLogits.second (cfg rest) a scores
    (keep scoreRun second_score_frame sinkInput)
  obtain ⟨c, valueRun, value⟩ := CandidateValueExecution.second (cfg rest) b probabilities
    (keep (scoreRun.concat normRun) second_normalization_frame valueInput)
  obtain ⟨t, lseRun, lse⟩ := CandidateLogSumExp.execute rest .second c (keep valueRun second_value_frame logits)
  have throughOutput : Trace (backend rest) limits (slice 369 36 ++ (slice 405 21 ++ (slice 426 9 ++ slice 435 11))) s t :=
    scoreRun.concat (normRun.concat (valueRun.concat lseRun))
  exact ⟨t, pin throughOutput second_source, ⟨keep lseRun second_lse_frame value, lse⟩⟩

private theorem attention_source :
    slice 282 87 ++ (slice 369 77 ++ (slice 446 5 ++ slice 451 5)) = slice 282 174 := rfl

private theorem first_round_frames :
    (["candidate_vto_copy_18", "candidate_vbmm_5"] : List RegionName).all
      (fun r => (slice 282 87).all (avoids r)) = Bool.true := by decide +kernel

private theorem second_round_frame : (slice 369 77).all (avoids "candidate_vbmm_7") = Bool.true :=
  by decide +kernel

private theorem first_sum_frame :
    (slice 369 77 ++ slice 446 5).all (avoids "candidate_vlogsumexp_2") = Bool.true :=
  by decide +kernel

private theorem second_sum_frame : (slice 446 5).all (avoids "candidate_vlogsumexp_3") = Bool.true :=
  by decide +kernel

private theorem joined_sum_frame : (slice 451 5).all (avoids "candidate_vcat_9") = Bool.true :=
  by decide +kernel

private theorem packed_head_frames :
    (["candidate_vcat_5", "candidate_vcat_6"] : List RegionName).all
      (fun r => (slice 369 77 ++ (slice 446 5 ++ slice 451 5)).all (avoids r)) = Bool.true := by
  decide +kernel

structure AttentionOutput (s : State Word) : Prop where
  query : CandidateScoreHeads.Query s
  key : CandidateScoreHeads.Key s
  values : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => lseCell (i / 8))

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate in
private theorem attention (rest : Algebra Word) (s : State Word) (input : CandidateExecutionPrefix.Ready s) :
    ∃ t, Trace (backend rest) limits (slice 282 174) s t ∧ AttentionOutput t := by
  obtain ⟨a, firstRun, first⟩ := first_sequence rest s input
  obtain ⟨b, secondRun, second⟩ := second_sequence rest a first
    (keep firstRun (checked_frame first_round_frames (by decide)) input.sink)
    (keep firstRun (checked_frame first_round_frames (by decide)) (fun i live => input.value i live))
  obtain ⟨c, valueRun, values⟩ := CandidateJoinedOutputs.values (primitive rest) b
    (keep secondRun second_round_frame first.values) second.values
  obtain ⟨t, lseRun, lse⟩ := CandidateJoinedOutputs.normalizers (projectionRest (primitive rest)) c
    (keep (secondRun.concat valueRun) first_sum_frame first.lse)
    (keep valueRun second_sum_frame second.lse)
  let tail := secondRun.concat (valueRun.concat lseRun)
  exact ⟨t, pin (firstRun.concat tail) attention_source,
    ⟨keep tail (checked_frame packed_head_frames (by decide)) first.query,
      keep tail (checked_frame packed_head_frames (by decide)) first.key,
      keep lseRun joined_sum_frame values, lse⟩⟩


private abbrev body := Kernels.candidate.surfaceBody
private abbrev newLimits := WitnessInput.bounds

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateRotary.Ready s)
    (gradient : CandidateProjections.Gradient s) (key : CandidateProjections.Key s)
    (value : CandidateProjections.Value s) :
    ∃ t, Trace (backend rest) newLimits ((body.drop 282).take 174) s t ∧ AttentionOutput t := by
  let seed := relabel names.symm s
  have prepared : CandidateExecutionPrefix.Ready seed :=
    ⟨source_memory (names := names) (source := "candidate_vmm_1") (by decide +kernel) input.query,
      source_memory (names := names) (source := "candidate_vcat") (by decide +kernel) input.queryRotary,
      source_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel) input.keyRotary,
      source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) input.sink,
      source_memory (names := names) (source := "candidate_vmm_8") (by decide +kernel) gradient,
      source_memory (names := names) (source := "candidate_vbmm_4") (by decide +kernel) key,
      source_memory (names := names) (source := "candidate_vbmm_5") (by decide +kernel) value⟩
  obtain ⟨t, ran, output⟩ := attention rest seed prepared
  exact ⟨relabel names t, CandidateAttentionSource.attention (backend rest) s t ran,
    ⟨target_memory (names := names) (target := "candidate_vcat_5") (by decide +kernel) output.query,
      target_memory (names := names) (target := "candidate_vcat_6") (by decide +kernel) output.key,
      target_memory (names := names) (target := "candidate_vcat_9") (by decide +kernel) output.values,
      target_memory (names := names) (target := "candidate_vcat_10") (by decide +kernel) output.lse⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateForward
