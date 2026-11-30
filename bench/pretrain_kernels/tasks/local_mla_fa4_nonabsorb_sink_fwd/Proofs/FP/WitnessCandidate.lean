import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateNormalizeScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateWeightStores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.CandidateSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.KeyNormalization

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessCandidate

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs FirstHeadRows bf fp model witnessRest headLane newCausalWord
   candidate_chunk2_ports candidate_chunk3_ports candidate_chunk4_ports
   candidateScoreHeadsPorts candidateFirstScorePorts candidateSecondHeadDotPorts candidateSecondScorePorts
   candidateSecondHeadDotWrites candidateSecondScoreWrites)
open VeriTile.Triton.FP.Structural.RegisterRenaming (sourceBounds)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyNormalization (retain_words)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput (bounds)
open WitnessFrames (memory head_rows framed_heads concatenate_prefix concatenate_tail covered)
open MiddleSource ScoreSource

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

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

private theorem capacitiesSecondHeadDot :
    ∀ r n, (r,n) ∈ candidateSecondHeadDotPorts → n ≤ sourceBounds secondHeadDotNames bounds r :=
  covered (by decide +kernel)

private theorem capacitiesSecond :
    ∀ r n, (r,n) ∈ candidateSecondScorePorts → n ≤ sourceBounds secondScoreNames bounds r :=
  covered (by decide +kernel)

private theorem normalizeFirst : CandidateNormalizeScores.FirstCapacity bounds := by
  constructor <;> decide +kernel

private theorem normalizeSecond : CandidateNormalizeScores.SecondCapacity bounds := by
  constructor <;> decide +kernel

private theorem output : CandidateSuffix.Capacity bounds := by
  constructor <;> decide +kernel

attribute [local irreducible] Kernels.candidate in
private theorem initial (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 90) s t ∧
      ProjectionPrefix.Projected "candidate_" t ∧
      MemoryAs t "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) := by
  obtain ⟨a, ranA, projected, sink⟩ := ProjectionPrefix.candidate_projection rest s inputs
  obtain ⟨t, ranB, sinkWords, frame⟩ :=
    SinkSource.candidate_trace rest bounds a (by decide +kernel) (by decide +kernel)
      (by decide +kernel) sink
  have keep (r : RegionName) (notScale : r ≠ "candidate_vmul_7") (notSink : r ≠ "candidate_vto_copy_14")
      (i : Nat) : t.mem r i = a.mem r i := frame r i notScale notSink
  exact ⟨t, concatenate_prefix (body := Kernels.candidate.surfaceBody) ranA ranB,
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

private structure Scored (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
private theorem scores (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (Kernels.candidate.surfaceBody.take 320) s t ∧ Scored t := by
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
  have ran147 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ranA ranB
  have ran196 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran147 ranC
  have ran266 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran196 ranD
  have ran294 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran266 ranE
  refine ⟨f, concatenate_prefix (body := Kernels.candidate.surfaceBody) ran294 ranF, keptSink, words, ?_, ?_, ?_, ?_⟩
  · exact memory (fun i => frameF "candidate_vbmm_1" i (by decide +kernel)) values
  · exact memory (fun i => frameF "candidate_vcat_2" i (by decide +kernel)) catQ
  · exact memory (fun i => frameF "candidate_vcat_3" i (by decide +kernel)) catK
  · exact memory (fun i => (frameF "candidate_vto_copy_6" i (by decide +kernel)).trans
      (frameE "candidate_vto_copy_6" i (by decide +kernel))) weightsD

#axiomsClean scores

private structure FirstProduct (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 393216 (fun a => bf (headLane Bool.true (decide (a % 192 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 393216 (fun a => bf (headLane Bool.false (decide (a % 192 = 0))))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  firstRows : FirstHeadRows s "candidate_vbmm_3" 8 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
private theorem first_product (rest : Algebra Word) (s : State Word) (input : Scored s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds ((Kernels.candidate.surfaceBody.drop 320).take 30) s t ∧
      FirstProduct t := by
  obtain ⟨a, ranA, probs, frameA⟩ :=
    CandidateNormalizeScores.first rest bounds s normalizeFirst input.scores input.sink
  obtain ⟨b, ranB, weighted, frameB⟩ :=
    CandidateWeightStores.first (witnessRest (remaining rest)) bounds a (by decide +kernel) (by decide +kernel) probs
  have keepB {r : RegionName} {n : Nat} {words : Nat → Cell Word}
      (outside : r ≠ "candidate_vto_copy_25") (before : MemoryAs a r n words) :
      MemoryAs b r n words := memory (fun i => frameB r i outside) before
  have values := keepB (by decide) (retain_words frameA (by decide +kernel) input.values)
  obtain ⟨t, ranC, product, frameC⟩ :=
    CandidateProjection.execute_first_value (witnessRest (remaining rest)) bounds b weighted values
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keep {r : RegionName} {n : Nat} {words : Nat → Cell Word}
      (a1 : r ∉ CandidateNormalizeScores.firstWrites.map Prod.fst) (a2 : r ≠ "candidate_vto_copy_25")
      (a3 : r ≠ "candidate_vbmm_3") (before : MemoryAs s r n words) :
      MemoryAs t r n words :=
    memory (fun i => frameC r i a3) (keepB a2 (retain_words frameA a1 before))
  have pieces : List.take 21 (Kernels.candidate.surfaceBody.drop 320) ++
      ((Kernels.candidate.surfaceBody.drop 341).take 5 ++ (Kernels.candidate.surfaceBody.drop 346).take 4) =
      (Kernels.candidate.surfaceBody.drop 320).take 30 := by
    have A := (List.take_add (l := Kernels.candidate.surfaceBody.drop 341) (i := 5) (j := 4)).symm
    have B := (List.take_add (l := Kernels.candidate.surfaceBody.drop 320) (i := 21) (j := 9)).symm
    rw [show (Kernels.candidate.surfaceBody.drop 346).take 4 =
      ((Kernels.candidate.surfaceBody.drop 341).drop 5).take 4 by rw [List.drop_drop]]
    rw [A]
    simpa only [List.drop_drop] using B
  rw [SinkSource.base_model] at ranA ⊢
  exact ⟨t, pieces ▸ ranA.concat (ranB.concat ranC),
    keep (by decide +kernel) (by decide) (by decide) input.sink,
    keep (by decide +kernel) (by decide) (by decide) input.values,
    keep (by decide +kernel) (by decide) (by decide) input.query,
    keep (by decide +kernel) (by decide) (by decide) input.keys,
    keep (by decide +kernel) (by decide) (by decide) input.outputWeights, product⟩

#axiomsClean first_product

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds Kernels.candidate.surfaceBody s t ∧
      t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, ranA, scored⟩ := scores rest s inputs
  obtain ⟨b, ranB, first⟩ := first_product rest a scored
  obtain ⟨c, ranC, dot, frameC⟩ :=
    ScoreExecution.secondHeadDot (remaining rest) bounds b capacitiesSecondHeadDot first.query first.keys
  obtain ⟨d, ranD, logits, frameD⟩ :=
    ScoreExecution.secondScore (remaining rest) bounds c capacitiesSecond dot
  have keepScores (r : RegionName) (a1 : r ∉ candidateSecondHeadDotWrites.map secondHeadDotNames.regions)
      (a2 : r ∉ candidateSecondScoreWrites.map secondScoreNames.regions) (i : Nat) :
      d.mem r i = b.mem r i :=
    (frameD r i a2).trans (frameC r i a1)
  have keptSink := memory (keepScores "candidate_vto_copy_14" (by decide +kernel) (by decide +kernel)) first.sink
  obtain ⟨e, ranE, prob, frameE⟩ := CandidateNormalizeScores.second rest bounds d normalizeSecond logits keptSink
  obtain ⟨f, ranF, weighted, frameF⟩ :=
    CandidateWeightStores.second (witnessRest (remaining rest)) bounds e (by decide +kernel) (by decide +kernel) prob
  have prepareOutput {r : RegionName} {n : Nat} {words : Nat → Cell Word}
      (a1 : r ∉ candidateSecondHeadDotWrites.map secondHeadDotNames.regions)
      (a2 : r ∉ candidateSecondScoreWrites.map secondScoreNames.regions)
      (a3 : r ∉ CandidateNormalizeScores.secondWrites.map Prod.fst)
      (a4 : r ≠ "candidate_vto_copy_29") (before : MemoryAs b r n words) : MemoryAs f r n words :=
    memory (fun i => frameF r i a4) (retain_words frameE a3 (memory (keepScores r a1 a2) before))
  have keptFirst := head_rows (fun i => frameF "candidate_vbmm_3" i (by decide))
    (framed_heads frameE (by decide +kernel)
      (head_rows (keepScores "candidate_vbmm_3" (by decide +kernel) (by decide +kernel)) first.firstRows))
  obtain ⟨t, ranTail, observed⟩ :=
    CandidateSuffix.execute (witnessRest (remaining rest)) bounds f output weighted
      (prepareOutput (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) first.values)
      keptFirst
      (prepareOutput (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) first.outputWeights)
  rw [SinkSource.base_model] at ranA ranB ranE ⊢
  have ran350 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ranA ranB
  have ran364 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran350 ranC
  have ran386 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran364 ranD
  have ran407 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran386 ranE
  have ran412 := concatenate_prefix (body := Kernels.candidate.surfaceBody) ran407 ranF
  exact ⟨t, concatenate_tail (body := Kernels.candidate.surfaceBody) ran412 ranTail, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessCandidate
