import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateScoreExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp model witnessRest headLane newCausalWord
   candidate_chunk2_ports candidate_chunk3_ports candidate_chunk4_ports
   candidateScoreHeadsPorts candidateFirstScorePorts)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open WitnessFrames (memory concatenate_prefix covered)
open MiddleSource ScoreSource
open RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

private abbrev oldBody := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev bounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev names := CandidateSource.names

private abbrev remaining (rest : Algebra Word) : Algebra Word :=
  projectionRest (SinkPreparation.literalRest rest)

private theorem capacities2 :
    ∀ r n, (r,n) ∈ candidate_chunk2_ports → n ≤ sourceBounds candidate2Names bounds r :=
  covered (by decide +kernel)

private theorem capacities3 :
    ∀ r n, (r,n) ∈ candidate_chunk3_ports → n ≤ sourceBounds candidate3Names bounds r :=
  covered (by decide +kernel)

private theorem capacities4 :
    ∀ r n, (r,n) ∈ candidate_chunk4_ports → n ≤ sourceBounds candidate4Names bounds r :=
  covered (by decide +kernel)

private theorem capacitiesHeads :
    ∀ r n, (r,n) ∈ candidateScoreHeadsPorts → n ≤ sourceBounds scoreHeadsNames bounds r :=
  covered (by decide +kernel)

private theorem capacitiesFirst :
    ∀ r n, (r,n) ∈ candidateFirstScorePorts → n ≤ sourceBounds firstScoreNames bounds r :=
  covered (by decide +kernel)

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate in
private theorem initial (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (oldBody.take 90) s t ∧
      ProjectionPrefix.Projected "candidate_" t ∧
      MemoryAs t "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) := by
  obtain ⟨a, ranA, projected, sink⟩ := ProjectionPrefix.candidate_projection rest s inputs
  obtain ⟨t, ranB, sinkWords, frame⟩ :=
    SinkSource.candidate_trace rest bounds a (by decide +kernel) (by decide +kernel)
      (by decide +kernel) sink
  have keep (r : RegionName) (notScale : r ≠ "candidate_vmul_7") (notSink : r ≠ "candidate_vto_copy_14")
      (i : Nat) : t.mem r i = a.mem r i := frame r i notScale notSink
  exact ⟨t, concatenate_prefix (body := oldBody) ranA ranB,
    ⟨memory (keep "input0" (by decide) (by decide)) projected.tokens,
      memory (keep "candidate_vto_copy" (by decide) (by decide)) projected.queryProjection,
      memory (keep "candidate_vto_copy_1" (by decide) (by decide)) projected.queryGamma,
      memory (keep "candidate_vto_copy_2" (by decide) (by decide)) projected.queryHeads,
      memory (keep "candidate_vto_copy_3" (by decide) (by decide)) projected.keyProjection,
      memory (keep "candidate_vto_copy_4" (by decide) (by decide)) projected.keyGamma,
      memory (keep "candidate_vto_copy_5" (by decide) (by decide)) projected.keyHeads,
      memory (keep "candidate_vto_copy_6" (by decide) (by decide)) projected.outputWeights⟩,
    sinkWords⟩

#axiomsClean initial

private structure ForwardScores (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate in
private theorem scores (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (oldBody.take 320) s t ∧ ForwardScores t := by
  obtain ⟨a, ranA, p, sink⟩ := initial rest s inputs
  obtain ⟨b, ⟨ranB, queryB, keyB, gammaB, headsB, weightsB, tokens⟩, frameB⟩ :=
    MiddleCandidate.run_candidate2 (remaining rest) bounds a capacities2 p.queryProjection p.queryGamma p.queryHeads
      p.keyProjection p.keyGamma p.keyHeads p.outputWeights p.tokens
  obtain ⟨c, ⟨ranC, queryC, latentC, preValue, headsC, weightsC⟩, frameC⟩ :=
    MiddleCandidate.run_candidate3 (remaining rest) bounds b capacities3 queryB keyB gammaB headsB weightsB tokens
  obtain ⟨d, ⟨ranD, rotaryQ, rotaryK, queryD, hdValue, headsD, weightsD⟩, frameD⟩ :=
    MiddleCandidate.run_candidate4 (remaining rest) bounds c capacities4 queryC latentC preValue headsC weightsC
  obtain ⟨e, ranE, values, catQ, catK, wideQ, wideK, frameE⟩ :=
    ScoreExecution.scoreHeads (remaining rest) bounds d capacitiesHeads rotaryQ rotaryK queryD hdValue headsD weightsD
  obtain ⟨f, ranF, words, frameF⟩ :=
    ScoreExecution.firstScore (remaining rest) bounds e capacitiesFirst wideQ wideK
  have keptSink : MemoryAs f "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) :=
    memory (fun i => (frameF "candidate_vto_copy_14" i (by decide +kernel)).trans
      ((frameE "candidate_vto_copy_14" i (by decide +kernel)).trans
        ((frameD "candidate_vto_copy_14" i (by decide +kernel)).trans
          ((frameC "candidate_vto_copy_14" i (by decide +kernel)).trans
            (frameB "candidate_vto_copy_14" i (by decide +kernel)))))) sink
  rw [SinkSource.base_model] at ranA ⊢
  have ran147 := concatenate_prefix (body := oldBody) ranA ranB
  have ran196 := concatenate_prefix (body := oldBody) ran147 ranC
  have ran266 := concatenate_prefix (body := oldBody) ran196 ranD
  have ran294 := concatenate_prefix (body := oldBody) ran266 ranE
  refine ⟨f, concatenate_prefix (body := oldBody) ran294 ranF, keptSink, words, ?_, ?_, ?_, ?_⟩
  · exact memory (fun i => frameF "candidate_vbmm_1" i (by decide +kernel)) values
  · exact memory (fun i => frameF "candidate_vcat_2" i (by decide +kernel)) catQ
  · exact memory (fun i => frameF "candidate_vcat_3" i (by decide +kernel)) catK
  · exact memory (fun i => (frameF "candidate_vto_copy_6" i (by decide +kernel)).trans
      (frameE "candidate_vto_copy_6" i (by decide +kernel))) weightsD

#axiomsClean scores

structure Ready (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

private theorem input_source {s : State Word} (input : ProjectionPrefix.Inputs s) :
    ProjectionPrefix.Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.tokens,
   source_memory (names := names) (by decide +kernel) input.queryProjection,
   source_memory (names := names) (by decide +kernel) input.queryGamma,
   source_memory (names := names) (by decide +kernel) input.queryHeads,
   source_memory (names := names) (by decide +kernel) input.keyProjection,
   source_memory (names := names) (by decide +kernel) input.keyGamma,
   source_memory (names := names) (by decide +kernel) input.keyHeads,
   source_memory (names := names) (by decide +kernel) input.outputWeights,
   source_memory (names := names) (by decide +kernel) input.sink⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) WitnessInput.bounds (Kernels.candidate.surfaceBody.take 320) s t ∧
      Ready t := by
  obtain ⟨t, ran, words⟩ := scores rest (relabel names.symm s) (input_source input)
  exact ⟨relabel names t, CandidateSource.transport (SinkPreparation.model rest) s t ran,
    ⟨target_memory (names := names) (by decide +kernel) words.sink,
     target_memory (names := names) (by decide +kernel) words.scores,
     target_memory (names := names) (by decide +kernel) words.values,
     target_memory (names := names) (by decide +kernel) words.query,
     target_memory (names := names) (by decide +kernel) words.keys,
     target_memory (names := names) (by decide +kernel) words.outputWeights⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.CandidateScoreExecution
