import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateNormalization
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateValuePaths
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev limits := WitnessInput.bounds
private abbrev slice (i n : Nat) := (Kernels.candidate.surfaceBody.drop i).take n

private abbrev configured :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog

private abbrev primitive (rest : Algebra Word) :=
  projectionRest (witnessRest (local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
    (withBf16Sums (local_mla_fa4_absorb_fwd.NormalizationWords.withKeyWidth (configured rest)))))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (before : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i live => (preserved M r i code frame s t ran.ran).trans (before i live)

private theorem checked {code : List ComputeStmt} {ports : List RegionName}
    (h : ports.all (fun r => code.all (avoids r)) = Bool.true)
    {r : RegionName} (here : r ∈ ports) : code.all (avoids r) = Bool.true :=
  List.all_eq_true.mp h r here

private theorem first_layout : (slice 329 21 ++ (slice 350 13 ++ slice 363 11)) = slice 329 45 := rfl

private theorem first_saved :
    (["candidate_vcat", "candidate_vcat_1", "candidate_vbmm", "candidate_vto_copy_22",
      "candidate_vto_copy_5", "candidate_vto_copy_6", "candidate_vto_copy_18"] : List RegionName).all
      (fun r => (slice 329 45).all (avoids r)) = Bool.true := by decide +kernel

private theorem second_layout :
    (slice 374 59 ++ (slice 433 21 ++ (slice 454 13 ++ slice 467 11))) = slice 374 104 := rfl

private theorem second_saved :
    (["candidate_vmm_4", "candidate_vlogsumexp", "candidate_vto_copy_5",
      "candidate_vto_copy_6", "candidate_vto_copy_18"] : List RegionName).all
      (fun r => (slice 374 104).all (avoids r)) = Bool.true := by decide +kernel

private theorem first_values_saved : (slice 363 11).all (avoids "candidate_vmm_4") = Bool.true :=
  by decide +kernel

private theorem second_values_saved : (slice 467 11).all (avoids "candidate_vmm_6") = Bool.true :=
  by decide +kernel

private theorem first_logits_saved : (slice 350 13).all (avoids "candidate_vcat_2") = Bool.true :=
  by decide +kernel

private theorem second_logits_saved : (slice 454 13).all (avoids "candidate_vcat_3") = Bool.true :=
  by decide +kernel

private theorem first_latents_saved : (slice 329 21).all (avoids "candidate_vto_copy_22") = Bool.true :=
  by decide +kernel

private theorem second_inputs_saved :
    (["candidate_vto_copy_18", "candidate_vto_copy_22"] : List RegionName).all
      (fun r => (slice 374 59).all (avoids r)) = Bool.true := by decide +kernel

private theorem second_latents_saved : (slice 433 21).all (avoids "candidate_vto_copy_22") = Bool.true :=
  by decide +kernel

private abbrev valueRows (s : State Word) (r : RegionName) :=
  MemoryAs s r 524288 (fun i => bf (CandidateValuePaths.rowWord i))

private structure First (s : State Word) : Prop where
  ready : CandidateScoreExecution.Ready s
  values : valueRows s "candidate_vmm_4"
  lse : MemoryAs s "candidate_vlogsumexp" 1024 lseCell

structure Output (start s : State Word) : Prop where
  firstValues : valueRows s "candidate_vmm_4"
  secondValues : valueRows s "candidate_vmm_6"
  firstLSE : MemoryAs s "candidate_vlogsumexp" 1024 lseCell
  secondLSE : MemoryAs s "candidate_vlogsumexp_1" 1024 lseCell
  keyHeads : ∀ i, s.mem "candidate_vto_copy_5" i = start.mem "candidate_vto_copy_5" i
  outputWeights : ∀ i, s.mem "candidate_vto_copy_6" i = start.mem "candidate_vto_copy_6" i
  sink : ∀ i, s.mem "candidate_vto_copy_18" i = start.mem "candidate_vto_copy_18" i

attribute [local irreducible] Kernels.candidate in
private theorem first (rest : Algebra Word) (s : State Word) (input : CandidateScoreExecution.Ready s)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i))) :
    ∃ t, Trace (backend rest) limits (slice 329 45) s t ∧ First t := by
  obtain ⟨a, normRun, probabilities, logits⟩ := CandidateNormalization.first (withBf16Sums (local_mla_fa4_absorb_fwd.NormalizationWords.withKeyWidth (configured rest))) s scores input.sink
  obtain ⟨b, valueRun, values⟩ := CandidateValuePaths.first.execute (primitive rest) a probabilities
    (keep normRun first_latents_saved input.latent)
  obtain ⟨t, lseRun, lse⟩ := CandidateLogSumExp.first rest b (keep valueRun first_logits_saved logits)
  have all := pin (normRun.concat (valueRun.concat lseRun)) first_layout
  refine ⟨t, all, ⟨?_, keep lseRun first_values_saved values, lse⟩⟩
  exact ⟨keep all (checked first_saved (by decide)) input.query,
    keep all (checked first_saved (by decide)) input.key,
    keep all (checked first_saved (by decide)) input.absorbed,
    keep all (checked first_saved (by decide)) input.latent,
    keep all (checked first_saved (by decide)) input.keyHeads,
    keep all (checked first_saved (by decide)) input.outputWeights,
    keep all (checked first_saved (by decide)) input.sink⟩

attribute [local irreducible] Kernels.candidate in
private theorem second (rest : Algebra Word) (s : State Word) (input : First s) :
    ∃ t, Trace (backend rest) limits (slice 374 104) s t ∧ Output s t := by
  obtain ⟨a, scoreRun, scores⟩ := CandidateScoreExecution.second (configured rest) s
    ⟨input.ready.query, input.ready.key, input.ready.latent, input.ready.absorbed⟩
  obtain ⟨b, normRun, probabilities, logits⟩ := CandidateNormalization.second (withBf16Sums (local_mla_fa4_absorb_fwd.NormalizationWords.withKeyWidth (configured rest))) a scores
    (keep scoreRun (checked second_inputs_saved (by decide)) input.ready.sink)
  obtain ⟨c, valueRun, values⟩ := CandidateValuePaths.second.execute (primitive rest) b probabilities
    (keep normRun second_latents_saved (keep scoreRun (checked second_inputs_saved (by decide)) input.ready.latent))
  obtain ⟨t, lseRun, lse⟩ := CandidateLogSumExp.second rest c (keep valueRun second_logits_saved logits)
  have all := pin (scoreRun.concat (normRun.concat (valueRun.concat lseRun))) second_layout
  refine ⟨t, all, ⟨keep all (checked second_saved (by decide)) input.values,
    keep lseRun second_values_saved values, keep all (checked second_saved (by decide)) input.lse, lse, ?_, ?_, ?_⟩⟩
  · exact fun i => preserved (backend rest) "candidate_vto_copy_5" i _
      (checked second_saved (by decide)) s t all.ran
  · exact fun i => preserved (backend rest) "candidate_vto_copy_6" i _
      (checked second_saved (by decide)) s t all.ran
  · exact fun i => preserved (backend rest) "candidate_vto_copy_18" i _
      (checked second_saved (by decide)) s t all.ran

private theorem layout : slice 329 45 ++ slice 374 104 = slice 329 149 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateScoreExecution.Ready s)
    (scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i))) :
    ∃ t, Trace (backend rest) limits (slice 329 149) s t ∧ Output s t := by
  obtain ⟨a, firstRun, rows⟩ := first rest s input scores
  obtain ⟨t, secondRun, result⟩ := second rest a rows
  refine ⟨t, pin (firstRun.concat secondRun) layout, ⟨result.firstValues, result.secondValues,
    result.firstLSE, result.secondLSE, ?_, ?_, ?_⟩⟩
  · exact fun i => (result.keyHeads i).trans (preserved (backend rest) "candidate_vto_copy_5" i _
      (checked first_saved (by decide)) s a firstRun.ran)
  · exact fun i => (result.outputWeights i).trans (preserved (backend rest) "candidate_vto_copy_6" i _
      (checked first_saved (by decide)) s a firstRun.ran)
  · exact fun i => (result.sink i).trans (preserved (backend rest) "candidate_vto_copy_18" i _
      (checked first_saved (by decide)) s a firstRun.ran)

#axiomsClean first
#axiomsClean second
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateAttention
