import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.Inputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.Preparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.Rotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.CandidateNumericalPrefixSource.Readout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateForward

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
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateNumericalPrefixSource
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

private abbrev cotangent (s : State Word) := MemoryAs s "input1" 131072 (fun _ => bf plus16)

private theorem read_inputs {s : State Word} (p : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) p.wq,
    source_memory (names := names) (by decide +kernel) p.gq,
    source_memory (names := names) (by decide +kernel) p.projQ,
    source_memory (names := names) (by decide +kernel) p.wk,
    source_memory (names := names) (by decide +kernel) p.gk,
    source_memory (names := names) (by decide +kernel) p.projK,
    source_memory (names := names) (by decide +kernel) p.wo,
    source_memory (names := names) (by decide +kernel) p.tokens⟩

attribute [local irreducible] local_mla_fa4_absorb_sink_dsink.Kernels.candidate in
private theorem donor (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : cotangent s) :
    ∃ t, Trace (backend rest) former (donorBody.take 456) s t ∧ Ready t := by
  obtain ⟨a, setup, prepared⟩ := CandidateExecutionPrefix.execute (configured rest) s inputs sinkInput gradient
  obtain ⟨t, ran, data⟩ := attention rest a prepared
  exact ⟨t, concatenate_prefix (body := donorBody) (offset := 282) (count := 174) setup ran,
    ⟨data.query, data.key, keep ran (by decide +kernel) prepared.value,
      keep ran (by decide +kernel) prepared.gradient, data.values, data.lse⟩⟩

private theorem layout (p : List ComputeStmt) :
    slice p 0 80 ++ (slice p 80 106 ++ (slice p 186 80 ++
      (slice p 266 16 ++ (slice p 282 87 ++ (slice p 369 77 ++ slice p 446 10))))) =
      p.take 456 := by
  unfold slice
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 77) (j := 369), ← List.take_add,
    ← List.drop_drop (i := 87) (j := 282), ← List.take_add,
    ← List.drop_drop (i := 16) (j := 266), ← List.take_add,
    ← List.drop_drop (i := 80) (j := 186), ← List.take_add,
    ← List.drop_drop (i := 106) (j := 80), ← List.take_add, ← List.take_add]

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sinkInput : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : cotangent s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 456) s t ∧ Ready t := by
  let M := backend rest
  obtain ⟨t, ran, data⟩ := donor rest (relabel names.symm s) (read_inputs inputs)
    (source_memory (names := names) (by decide +kernel) sinkInput)
    (source_memory (names := names) (by decide +kernel) gradient)
  open CandidateNumericalPrefixSource in
  have aligned := join CandidateNumericalPrefixSource.Inputs.correspondence (join Preparation.correspondence
    (join Rotation.correspondence (join Projection.correspondence
      (join First.correspondence (join Second.correspondence Readout.correspondence)))))
  have safe := append (CandidateNumericalPrefixSource.Inputs.bounded M) (append (Preparation.bounded M)
    (append (Rotation.bounded M) (append (Projection.bounded M)
      (append (First.bounded M) (append (Second.bounded M) (Readout.bounded M))))))
  have binding : ProgramCorrespondence names (donorBody.take 456) (targetBody.take 456) := by
    rw [← layout donorBody, ← layout targetBody]
    exact aligned
  have capacities : Transfers M former (sourceBounds names limits) (donorBody.take 456) := by
    rw [← layout donorBody]
    exact safe
  exact ⟨relabel names t, transfer M _ _ s t binding capacities ran,
    ⟨target_memory (names := names) (by decide +kernel) data.query,
      target_memory (names := names) (by decide +kernel) data.key,
      target_memory (names := names) (by decide +kernel) data.values,
      target_memory (names := names) (by decide +kernel) data.upstream,
      target_memory (names := names) (by decide +kernel) data.joinedValues,
      target_memory (names := names) (by decide +kernel) data.normalizers⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.CandidateForward
