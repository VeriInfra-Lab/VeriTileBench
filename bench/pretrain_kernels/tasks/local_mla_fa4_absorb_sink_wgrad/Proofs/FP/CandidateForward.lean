import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidatePrepared
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.Rotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.Upstream
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource.Join

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.CandidateAttentionSource
  (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 25000000

private abbrev configured := CandidateLogWord.withLog
private abbrev primitive (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.primitive (withBf16Sums (configured rest))
private abbrev sink (s : State Word) :=
  MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16)
private abbrev stage (offset count : Nat) := slice donorBody offset count

private theorem checked_frame {code : List ComputeStmt} {ports : List RegionName}
    (checked : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (present : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp checked r present

private theorem first_source :
    stage 282 46 ++ (stage 328 21 ++ (stage 349 9 ++ stage 358 11)) = stage 282 87 := rfl

private theorem first_score_frame : (stage 282 46).all (avoids "candidate_vto_copy_18") = Bool.true :=
  by decide +kernel

private theorem first_normalization_frame :
    (stage 282 46 ++ stage 328 21).all (avoids "candidate_vbmm_5") = Bool.true :=
  by decide +kernel

private theorem first_value_frame : (stage 349 9).all (avoids "candidate_vcat_7") = Bool.true :=
  by decide +kernel

private theorem first_head_frames :
    (["candidate_vcat_5", "candidate_vcat_6"] : List RegionName).all
      (fun r => (stage 328 21 ++ (stage 349 9 ++ stage 358 11)).all (avoids r)) = Bool.true :=
  by decide +kernel

private theorem first_lse_frame : (stage 358 11).all (avoids "candidate_vbmm_7") = Bool.true :=
  by decide +kernel

private structure FirstOutput (s : State Word) : Prop where
  query : CandidateAttentionScores.Query s
  key : CandidateAttentionScores.Key s
  values : MemoryAs s "candidate_vbmm_7" 131072 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
private theorem first_sequence (rest : Algebra Word) (s : State Word) (input : CandidateExecutionPrefix.Ready s) :
    ∃ t, Trace (backend rest) former (stage 282 87) s t ∧ FirstOutput t := by
  obtain ⟨a, scoreRun, scores, query, key⟩ := CandidateAttentionScores.first (configured rest) s input
  obtain ⟨b, normRun, logits, probabilities⟩ := CandidateNormalization.first.execute (configured rest) a scores
    (keep scoreRun first_score_frame input.sink)
  have normPrefix := scoreRun.concat normRun
  obtain ⟨c, valueRun, value⟩ := CandidateValueExecution.first (primitive rest) b probabilities
    (keep normPrefix first_normalization_frame input.value)
  obtain ⟨t, lseRun, lse⟩ := CandidateLogSumExp.execute rest .first c
    (keep valueRun first_value_frame logits)
  have throughValues : Trace (backend rest) former (stage 328 21 ++ (stage 349 9 ++ stage 358 11)) a t :=
    normRun.concat (valueRun.concat lseRun)
  exact ⟨t, pin (scoreRun.concat throughValues) first_source,
    ⟨keep throughValues (checked_frame first_head_frames (by decide)) query,
      keep throughValues (checked_frame first_head_frames (by decide)) key,
      keep lseRun first_lse_frame value, lse⟩⟩

private theorem second_source :
    stage 369 36 ++ (stage 405 21 ++ (stage 426 9 ++ stage 435 11)) = stage 369 77 := rfl

private theorem second_score_frame : (stage 369 36).all (avoids "candidate_vto_copy_18") = Bool.true :=
  by decide +kernel

private theorem second_normalization_frame :
    (stage 369 36 ++ stage 405 21).all (avoids "candidate_vbmm_5") = Bool.true :=
  by decide +kernel

private theorem second_value_frame : (stage 426 9).all (avoids "candidate_vcat_8") = Bool.true :=
  by decide +kernel

private theorem second_lse_frame : (stage 435 11).all (avoids "candidate_vbmm_9") = Bool.true :=
  by decide +kernel

private structure SecondOutput (s : State Word) : Prop where
  values : MemoryAs s "candidate_vbmm_9" 131072 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
private theorem second_sequence (rest : Algebra Word) (s : State Word) (input : FirstOutput s)
    (sinkInput : sink s) (valueInput : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) former (stage 369 77) s t ∧ SecondOutput t := by
  obtain ⟨a, scoreRun, scores⟩ := CandidateAttentionScores.second (configured rest) s input.query input.key
  obtain ⟨b, normRun, logits, probabilities⟩ := CandidateNormalization.second.execute (configured rest) a scores
    (keep scoreRun second_score_frame sinkInput)
  obtain ⟨c, valueRun, value⟩ := CandidateValueExecution.second (primitive rest) b probabilities
    (keep (scoreRun.concat normRun) second_normalization_frame valueInput)
  obtain ⟨t, lseRun, lse⟩ := CandidateLogSumExp.execute rest .second c (keep valueRun second_value_frame logits)
  have throughOutput : Trace (backend rest) former (stage 369 36 ++ (stage 405 21 ++ (stage 426 9 ++ stage 435 11))) s t :=
    scoreRun.concat (normRun.concat (valueRun.concat lseRun))
  exact ⟨t, pin throughOutput second_source, ⟨keep lseRun second_lse_frame value, lse⟩⟩

private theorem attention_source :
    stage 282 87 ++ (stage 369 77 ++ (stage 446 5 ++ stage 451 5)) = stage 282 174 := rfl

private theorem first_round_frames :
    (["candidate_vto_copy_18", "candidate_vbmm_5"] : List RegionName).all
      (fun r => (stage 282 87).all (avoids r)) = Bool.true := by decide +kernel

private theorem second_round_frame : (stage 369 77).all (avoids "candidate_vbmm_7") = Bool.true :=
  by decide +kernel

private theorem first_sum_frame :
    (stage 369 77 ++ stage 446 5).all (avoids "candidate_vlogsumexp_2") = Bool.true :=
  by decide +kernel

private theorem second_sum_frame : (stage 446 5).all (avoids "candidate_vlogsumexp_3") = Bool.true :=
  by decide +kernel

private theorem joined_sum_frame : (stage 451 5).all (avoids "candidate_vcat_9") = Bool.true :=
  by decide +kernel

private structure AttentionOutput (s : State Word) : Prop where
  query : CandidateAttentionScores.Query s
  key : CandidateAttentionScores.Key s
  values : MemoryAs s "candidate_vcat_9" 262144 (fun _ => bf plus16)
  lse : MemoryAs s "candidate_vcat_10" 2048 (fun i => lseCell (i / 8))

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
private theorem attention (rest : Algebra Word) (s : State Word) (input : CandidateExecutionPrefix.Ready s) :
    ∃ t, Trace (backend rest) former (stage 282 174) s t ∧ AttentionOutput t := by
  obtain ⟨a, firstRun, first⟩ := first_sequence rest s input
  obtain ⟨b, secondRun, second⟩ := second_sequence rest a first
    (keep firstRun (checked_frame first_round_frames (by decide)) input.sink)
    (keep firstRun (checked_frame first_round_frames (by decide)) input.value)
  obtain ⟨c, valueRun, values⟩ := CandidateJoinedOutputs.values (primitive rest) b
    (keep secondRun second_round_frame first.values) second.values
  obtain ⟨t, lseRun, lse⟩ := CandidateJoinedOutputs.normalizers (primitive rest) c
    (keep (secondRun.concat valueRun) first_sum_frame first.lse)
    (keep valueRun second_sum_frame second.lse)
  exact ⟨t, pin (firstRun.concat (secondRun.concat (valueRun.concat lseRun))) attention_source,
    ⟨keep (secondRun.concat (valueRun.concat lseRun)) (by decide +kernel) first.query,
      keep (secondRun.concat (valueRun.concat lseRun)) (by decide +kernel) first.key,
      keep lseRun joined_sum_frame values, lse⟩⟩


structure Ready (s : State Word) : Prop where
  query : CandidateAttentionScores.Query s
  key : CandidateAttentionScores.Key s
  values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)
  upstream : MemoryAs s "candidate_vmm_8" 262144 (fun _ => bf plus16)
  joinedValues : MemoryAs s "candidate_vcat_9" 262144 (fun _ => bf plus16)
  normalizers : MemoryAs s "candidate_vcat_10" 2048 (fun i => lseCell (i / 8))
  latentKey : MemoryAs s "candidate_vto_copy_22" 131072
    (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)

private theorem numeric_layout :
    stage 90 176 ++ (stage 266 8 ++ (stage 274 4 ++ (stage 278 4 ++ stage 282 174))) = stage 90 366 := rfl

attribute [local irreducible] local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
private theorem numeric (rest : Algebra Word) (s : State Word) (input : Prepared "candidate_" s)
    (sinkInput : sink s) (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) former (stage 90 366) s t ∧ Ready t := by
  obtain ⟨a, rotation, rotary⟩ := CandidateAttentionInput.execute (withBf16Sums (configured rest)) s input
  obtain ⟨b, gradientRun, upstream⟩ := CandidateGradientProjection.execute (primitive rest) a
    (keep rotation (by decide +kernel) gradient) rotary.outputWeight
  obtain ⟨c, keyRun, key⟩ := CandidateKeyValue.Key.execute (primitive rest) b
    (keep gradientRun (by decide +kernel) rotary.keyLatent)
    (keep gradientRun (by decide +kernel) rotary.keyHeads)
  have throughKey := gradientRun.concat keyRun
  obtain ⟨d, valueRun, value⟩ := CandidateKeyValue.Value.execute (primitive rest) c
    (keep throughKey (by decide +kernel) rotary.keyLatent)
    (keep throughKey (by decide +kernel) rotary.keyHeads)
  have afterRotary := gradientRun.concat (keyRun.concat valueRun)
  have attnInput : CandidateExecutionPrefix.Ready d :=
    ⟨keep (rotation.concat afterRotary) (by decide +kernel) sinkInput,
      keep afterRotary (by decide +kernel) rotary.query, keep afterRotary (by decide +kernel) rotary.queryRotation,
      keep afterRotary (by decide +kernel) rotary.keyRotation, keep valueRun (by decide +kernel) key, value,
      keep (keyRun.concat valueRun) (by decide +kernel) upstream⟩
  obtain ⟨t, run, outputs⟩ := attention rest d attnInput
  have tail := gradientRun.concat (keyRun.concat (valueRun.concat run))
  exact ⟨t, pin (rotation.concat tail) numeric_layout,
    ⟨outputs.query, outputs.key, keep run (by decide +kernel) value,
      keep run (by decide +kernel) attnInput.gradient, outputs.values, outputs.lse,
      keep tail (by decide +kernel) rotary.keyLatent⟩⟩

private abbrev prepNames := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.CandidatePreparationSource.names

private theorem port {s : State Word} {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (same : names.regions r = prepNames.regions r) (known : MemoryAs s r n word) :
    MemoryAs (relabel names.symm (relabel prepNames s)) r n word :=
  source_memory (names := names) same (target_memory (names := prepNames) rfl known)

private theorem prepared {s : State Word} (known : Prepared "candidate_" s) :
    Prepared "candidate_" (relabel names.symm (relabel prepNames s)) :=
  ⟨port (by decide +kernel) known.tokens, port (by decide +kernel) known.queryWeight,
   port (by decide +kernel) known.queryGain, port (by decide +kernel) known.queryHeads,
   port (by decide +kernel) known.keyWeight, port (by decide +kernel) known.keyGain,
   port (by decide +kernel) known.keyHeads, port (by decide +kernel) known.outputWeight⟩

private theorem layout (p : List ComputeStmt) :
    slice p 90 176 ++ (slice p 266 8 ++ (slice p 274 4 ++ (slice p 278 4 ++
      (slice p 282 87 ++ (slice p 369 77 ++ slice p 446 10))))) = slice p 90 366 := by
  unfold slice
  rw [← List.drop_drop (i := 77) (j := 369), ← List.take_add,
    ← List.drop_drop (i := 87) (j := 282), ← List.take_add,
    ← List.drop_drop (i := 4) (j := 278), ← List.take_add,
    ← List.drop_drop (i := 4) (j := 274), ← List.take_add,
    ← List.drop_drop (i := 8) (j := 266), ← List.take_add,
    ← List.drop_drop (i := 176) (j := 90), ← List.take_add]

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (targetBody.take 456) s t ∧ Ready t := by
  let M := backend rest
  obtain ⟨p, setup, known, sinkWords⟩ := CandidatePrepared.execute rest s inputs sinkInput
  let a := relabel prepNames p
  obtain ⟨b, ran, data⟩ := numeric rest (relabel names.symm a) (prepared known)
    (port (by decide +kernel) sinkWords)
    (source_memory (names := names) (by decide +kernel) (keep setup (by decide +kernel) gradient))
  have binding := join CandidateAttentionSource.Rotation.correspondence (join CandidateAttentionSource.Upstream.correspondence
    (join CandidateAttentionSource.Key.correspondence (join CandidateAttentionSource.Value.correspondence
      (join CandidateAttentionSource.First.correspondence
        (join CandidateAttentionSource.Second.correspondence CandidateAttentionSource.Join.correspondence)))))
  have caps := append (CandidateAttentionSource.Rotation.bounded M) (append (CandidateAttentionSource.Upstream.bounded M)
    (append (CandidateAttentionSource.Key.bounded M) (append (CandidateAttentionSource.Value.bounded M)
      (append (CandidateAttentionSource.First.bounded M)
        (append (CandidateAttentionSource.Second.bounded M) (CandidateAttentionSource.Join.bounded M))))))
  have exactCode : ProgramCorrespondence names (slice donorBody 90 366) (slice targetBody 90 366) := by
    rw [← layout donorBody, ← layout targetBody]
    exact binding
  have valid : Transfers M former (sourceBounds names limits) (slice donorBody 90 366) := by
    rw [← layout donorBody]
    exact caps
  have forward := transfer M _ _ a b exactCode valid ran
  exact ⟨relabel names b, concatenate_prefix (body := targetBody) (offset := 90) (count := 366) setup forward,
    ⟨target_memory (names := names) (by decide +kernel) data.query,
      target_memory (names := names) (by decide +kernel) data.key,
      target_memory (names := names) (by decide +kernel) data.values,
      target_memory (names := names) (by decide +kernel) data.upstream,
      target_memory (names := names) (by decide +kernel) data.joinedValues,
      target_memory (names := names) (by decide +kernel) data.normalizers,
      target_memory (names := names) (by decide +kernel) data.latentKey⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.CandidateForward
