import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.Preparation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.InitialCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.OutputAndSink
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.KeyWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateMiddleSource.Middle
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleCandidate
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.CandidateScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp headLane headLane32 newCausalWord one16
   candidate_chunk2_ports candidate_chunk3_ports candidate_chunk4_ports
   candidateScoreHeadsPorts candidateFirstScorePorts)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd
open ProjectionPrefix (Inputs Projected)
open RenamedMemory (source_memory target_memory)
open WitnessFrames (covered concatenate_prefix)
open MiddleSource (candidate2Names candidate3Names candidate4Names)
open ScoreSource (scoreHeadsNames firstScoreNames)
open ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 14000000

private abbrev prep := CandidatePreparationSource.names
private abbrev names := CandidateMiddleSource.names
private abbrev bounds := CandidateMiddleSource.former
private abbrev limits := CandidateMiddleSource.limits
private abbrev body := CandidateMiddleSource.targetBody
private abbrev donor := CandidateMiddleSource.donorBody
private abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count

private theorem initial_layout :
    slice body 0 70 ++ (slice body 70 15 ++ slice body 85 5) = body.take 90 := rfl

private theorem initial_trace (M : Algebra Word) (s t : State Word)
    (ran : Trace M bounds Preparation.candidateCode (relabel prep.symm s) t) :
    Trace M limits (body.take 90) s (relabel prep t) := by
  open CandidatePreparationSource in
    rw [← initial_layout]
    exact transfer M _ _ s t
      (join InitialCasts.correspondence (join OutputAndSink.correspondence KeyWeights.correspondence))
      (append (InitialCasts.bounded M) (append (OutputAndSink.bounded M) (KeyWeights.bounded M))) ran

private theorem normalize_input {s : State Word} (input : Inputs s) : Inputs (relabel prep.symm s) :=
  ⟨source_memory (names := prep) (by decide +kernel) input.tokens,
   source_memory (names := prep) (by decide +kernel) input.queryProjection,
   source_memory (names := prep) (by decide +kernel) input.queryGamma,
   source_memory (names := prep) (by decide +kernel) input.queryHeads,
   source_memory (names := prep) (by decide +kernel) input.keyProjection,
   source_memory (names := prep) (by decide +kernel) input.keyGamma,
   source_memory (names := prep) (by decide +kernel) input.keyHeads,
   source_memory (names := prep) (by decide +kernel) input.outputWeights,
   source_memory (names := prep) (by decide +kernel) input.sink⟩

private theorem projected_port {s : State Word} {r : RegionName} {n : Nat} {w : Nat → Cell Word}
    (same : names.regions r = prep.regions r) (word : MemoryAs s r n w) :
    MemoryAs (relabel names.symm (relabel prep s)) r n w :=
  source_memory (names := names) same (target_memory (names := prep) rfl word)

private theorem prepared {s : State Word} (input : Projected "candidate_" s) :
    Projected "candidate_" (relabel names.symm (relabel prep s)) :=
  ⟨projected_port (by decide +kernel) input.tokens,
   projected_port (by decide +kernel) input.queryProjection,
   projected_port (by decide +kernel) input.queryGamma,
   projected_port (by decide +kernel) input.queryHeads,
   projected_port (by decide +kernel) input.keyProjection,
   projected_port (by decide +kernel) input.keyGamma,
   projected_port (by decide +kernel) input.keyHeads,
   projected_port (by decide +kernel) input.outputWeights⟩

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

private theorem score_layout :
    slice donor 90 57 ++ (slice donor 147 49 ++ (slice donor 196 70 ++
      (slice donor 266 28 ++ slice donor 294 26))) = slice donor 90 230 := rfl

structure Ready (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  normalizedKey : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => bf one16)
  firstQuery : MemoryAs s "candidate_vto_copy_23" 196608
    (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (model rest) limits (body.take 320) s t ∧ Ready t := by
  let cfg := projectionRest (literalRest rest)
  obtain ⟨p, prelude, projected, sink⟩ :=
    Preparation.candidate rest (relabel prep.symm s) (normalize_input inputs)
  let a := relabel prep p
  have atA := initial_trace (model rest) s p prelude
  have ready := prepared projected
  obtain ⟨b, ⟨ranB, queryB, keyB, gammaB, headsB, weightsB, tokens⟩, _⟩ :=
    MiddleCandidate.run_candidate2 cfg bounds (relabel names.symm a) capacities2
      ready.queryProjection ready.queryGamma ready.queryHeads
      ready.keyProjection ready.keyGamma ready.keyHeads ready.outputWeights ready.tokens
  obtain ⟨c, ⟨ranC, queryC, latentC, preValue, headsC, weightsC⟩, _⟩ :=
    MiddleCandidate.run_candidate3 cfg bounds b capacities3 queryB keyB gammaB headsB weightsB tokens
  obtain ⟨d, ⟨ranD, rotaryQ, rotaryK, queryD, hdValue, headsD, weightsD⟩, _⟩ :=
    MiddleCandidate.run_candidate4 cfg bounds c capacities4 queryC latentC preValue headsC weightsC
  obtain ⟨e, ranE, values, catQ, catK, wideQ, wideK, _⟩ :=
    ScoreExecution.scoreHeads cfg bounds d capacitiesHeads rotaryQ rotaryK queryD hdValue headsD weightsD
  obtain ⟨f, ranF, scores, _⟩ := ScoreExecution.firstScore cfg bounds e capacitiesFirst wideQ wideK
  have donorRun : Trace (model rest) bounds (slice donor 90 230) (relabel names.symm a) f :=
    pin (ranB.concat (ranC.concat (ranD.concat (ranE.concat ranF)))) score_layout
  have scoreRun := CandidateMiddleSource.Middle.transport (model rest) a f donorRun
  refine ⟨relabel names f,
    concatenate_prefix (body := body) (offset := 90) (count := 230) atA scoreRun, ?_⟩
  exact ⟨keep scoreRun (by decide +kernel) (target_memory (names := prep) (by decide +kernel) sink),
    target_memory (names := names) (by decide +kernel) scores,
    target_memory (names := names) (by decide +kernel) (keep ranF (by decide +kernel) values),
    target_memory (names := names) (by decide +kernel) (keep ranF (by decide +kernel) catQ),
    target_memory (names := names) (by decide +kernel) (keep ranF (by decide +kernel) catK),
    target_memory (names := names) (by decide +kernel) (keep (ranE.concat ranF) (by decide +kernel) weightsD),
    target_memory (names := names) (by decide +kernel) (keep (ranE.concat ranF) (by decide +kernel) hdValue),
    target_memory (names := names) (by decide +kernel) (keep ranF (by decide +kernel) wideQ)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.CandidateScores
