import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateSinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateGradientReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ReferencePrefix (Inputs)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open WitnessFrames (concatenate_prefix concatenate_tail)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateLogSumExp (backend)
open CandidateJoinedOutputs (lseCell)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000

private abbrev limits := WitnessInput.bounds
private abbrev surface := Kernels.candidate.surfaceBody
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth (withLog rest))

private abbrev primitive (rest : Algebra Word) := witnessRest (literalRest (cfg rest))

private abbrev sink (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)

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

attribute [local irreducible] Kernels.candidate in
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

attribute [local irreducible] Kernels.candidate in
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

private structure AttentionOutput (s : State Word) : Prop where
  values : MemoryAs s "candidate_vcat_9" 524288 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => lseCell (i / 8))

attribute [local irreducible] Kernels.candidate in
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
  exact ⟨t, pin (firstRun.concat (secondRun.concat (valueRun.concat lseRun))) attention_source,
    ⟨keep lseRun joined_sum_frame values, lse⟩⟩

private abbrev base (seq : Sequence) := (CandidateGradientReduction.layout seq .upstream).offset

private theorem gradient_source (seq : Sequence) :
    slice (base seq) 21 ++ (slice (base seq + 21) 15 ++ slice (base seq + 36) 16) =
      slice (base seq) 52 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
private theorem gradient_sequence (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : AttentionOutput s) (sinkInput : sink s)
    (gradient : MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice (base seq) 52) s t ∧
      MemoryAs t (CandidateGradientReduction.layout seq .negate).result 8 (fun _ => fp zero32.neg) := by
  obtain ⟨a, valueRun, valueGradients⟩ := CandidateGradientReduction.value_gradients rest seq s gradient input.values
  obtain ⟨b, sinkRun, weights⟩ := CandidateSinkProbability.execute rest seq a
    (keep valueRun (by cases seq <;> decide +kernel) sinkInput)
    (keep valueRun (by cases seq <;> decide +kernel) input.lse)
  obtain ⟨t, sumRun, result⟩ := CandidateGradientReduction.sink_gradients rest seq b weights
    (keep sinkRun (by cases seq <;> decide +kernel) valueGradients)
  have middle : Trace (backend rest) limits (slice (base seq + 21) 15) a b := by cases seq <;> exact sinkRun
  have last : Trace (backend rest) limits (slice (base seq + 36) 16) b t := by cases seq <;> exact sumRun
  exact ⟨t, pin (valueRun.concat (middle.concat last)) (gradient_source seq), result⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits surface s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, preparation, prepared⟩ := CandidateExecutionPrefix.execute (withLog rest) s inputs sinkInput gradient
  obtain ⟨b, attentionRun, outputs⟩ := attention rest a prepared
  have at456 := concatenate_prefix (body := surface) preparation attentionRun
  have sinkAt456 := keep attentionRun (by decide +kernel) prepared.sink
  have gradientAt456 := keep attentionRun (by decide +kernel) prepared.gradient
  obtain ⟨c, first, firstGrad⟩ := gradient_sequence rest .first b outputs sinkAt456 gradientAt456
  have still : AttentionOutput c :=
    ⟨keep first (by decide +kernel) outputs.values, keep first (by decide +kernel) outputs.lse⟩
  obtain ⟨d, second, secondGrad⟩ := gradient_sequence rest .second c still
    (keep first (by decide +kernel) sinkAt456)
    (keep first (by decide +kernel) gradientAt456)
  have firstGradAt560 := keep second (by decide +kernel) firstGrad
  obtain ⟨t, finish, result⟩ := CandidateOutput.execute (projectionRest (primitive rest)) d
    (firstGradAt560 0 (by decide)) (secondGrad 0 (by decide))
  have at508 := concatenate_prefix (body := surface) at456 first
  have at560 := concatenate_prefix (body := surface) at508 second
  exact ⟨t, concatenate_tail (body := surface) at560 finish, result⟩

#axiomsClean first_sequence
#axiomsClean second_sequence
#axiomsClean attention
#axiomsClean gradient_sequence
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateExecution
