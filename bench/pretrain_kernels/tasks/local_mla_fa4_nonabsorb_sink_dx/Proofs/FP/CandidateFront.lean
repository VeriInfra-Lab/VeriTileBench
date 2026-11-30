import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkStart.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkScores.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.CandidateScoreTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateFront

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp newCausalWord headLane headLane32 one16 sixteen32 inverse16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs Projected candidate_projection)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 35500
set_option maxHeartbeats 21000000
attribute [local irreducible] relabel

private abbrev fwdBody := local_mla_fa4_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds

structure Ready (s : State Word) : Prop where
  projected : Projected "candidate_" s
  sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16)
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalWord i))
  values : MemoryAs s "candidate_vbmm_1" 262144 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))
  normalizedKey : MemoryAs s "candidate_vto_copy_21" 65536 (fun _ => bf one16)
  firstQuery : MemoryAs s "candidate_vto_copy_22" 196608
    (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))
  firstKey : MemoryAs s "candidate_vto_copy_23" 196608
    (fun i => fp (headLane32 Bool.false (decide (i % 192 = 0))))
  queryRaw : MemoryAs s "candidate_vto_copy_18" 65536 (fun _ => fp sixteen32)
  keyRaw : MemoryAs s "candidate_vto_copy_20" 65536 (fun _ => fp sixteen32)
  queryInverse : MemoryAs s "candidate_vrsqrt" 256 (fun _ => fp inverse16)
  keyInverse : MemoryAs s "candidate_vrsqrt_1" 256 (fun _ => fp inverse16)

attribute [local irreducible] Kernels.candidate in
private theorem start (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) limits (body.take 90) s t ∧ Projected "candidate_" t ∧
      MemoryAs t "candidate_vto_copy_14" 8 (fun _ => bf negativeInf16) := by
  let names := CandidateSinkStart.names
  have seed : Inputs (relabel names.symm s) :=
    ⟨source_memory (names := names) (by decide +kernel) input.tokens,
     source_memory (names := names) (by decide +kernel) input.queryProjection,
     source_memory (names := names) (by decide +kernel) input.queryGamma,
     source_memory (names := names) (by decide +kernel) input.queryHeads,
     source_memory (names := names) (by decide +kernel) input.keyProjection,
     source_memory (names := names) (by decide +kernel) input.keyGamma,
     source_memory (names := names) (by decide +kernel) input.keyHeads,
     source_memory (names := names) (by decide +kernel) input.outputWeights,
     source_memory (names := names) (by decide +kernel) input.sink⟩
  obtain ⟨a, ra, p, sink⟩ := candidate_projection rest (relabel names.symm s) seed
  obtain ⟨t, rt, value, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.SinkSource.candidate_trace rest CandidateSinkStart.former a
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sink
  have ran := concatenate_prefix (body := fwdBody) (offset := 80) (count := 10) ra rt
  have moved := CandidateSinkStart.Block.transport (model rest) s t ran
  exact ⟨relabel names t, moved,
    ⟨target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.tokens),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.queryProjection),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.queryGamma),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.queryHeads),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.keyProjection),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.keyGamma),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.keyHeads),
     target_memory (names := names) (by decide +kernel) (keep rt (by decide +kernel) p.outputWeights)⟩,
    target_memory (names := names) (by decide +kernel) value⟩

private theorem prepared_word {s : State Word}
    (port midway read : RegionName) {n : Nat} {value : Nat → Cell Word}
    (a : local_mla_fa4_nonabsorb_dx.CandidateScoreTail.names.regions port = midway)
    (b : CandidateSinkScores.names.regions midway = read)
    (data : MemoryAs s read n value) :
    MemoryAs (relabel local_mla_fa4_nonabsorb_dx.CandidateScoreTail.names.symm
      (relabel CandidateSinkScores.names.symm s)) port n value :=
  source_memory a (source_memory b data)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) limits (body.take 320) s t ∧ Ready t := by
  obtain ⟨a, front, p, sink⟩ := start rest s input
  let names := CandidateSinkScores.names
  let donor := relabel names.symm a
  have upstream : local_mla_fa4_nonabsorb_dx.CandidateScoreTail.Prepared donor :=
    ⟨prepared_word "input0" "input0" "input0" (by decide +kernel) (by decide +kernel) p.tokens,
     prepared_word "candidate_vto_copy" "candidate_vto_copy" "candidate_vto_copy" (by decide +kernel) (by decide +kernel) p.queryProjection,
     prepared_word "candidate_vto_copy_1" "candidate_vto_copy_1" "candidate_vto_copy_1" (by decide +kernel) (by decide +kernel) p.queryGamma,
     prepared_word "candidate_vto_copy_2" "candidate_vto_copy_2" "candidate_vto_copy_2" (by decide +kernel) (by decide +kernel) p.queryHeads,
     prepared_word "candidate_vto_copy_3" "candidate_vto_copy_3" "candidate_vto_copy_3" (by decide +kernel) (by decide +kernel) p.keyProjection,
     prepared_word "candidate_vto_copy_4" "candidate_vto_copy_4" "candidate_vto_copy_4" (by decide +kernel) (by decide +kernel) p.keyGamma,
     prepared_word "candidate_vto_copy_5" "candidate_vto_copy_16" "candidate_vto_copy_5" (by decide +kernel) (by decide +kernel) p.keyHeads,
     prepared_word "candidate_vto_copy_6" "candidate_vto_copy_6" "candidate_vto_copy_6" (by decide +kernel) (by decide +kernel) p.outputWeights⟩
  obtain ⟨t, rt, score⟩ := local_mla_fa4_nonabsorb_dx.CandidateScoreTail.execute rest donor upstream
  have moved := CandidateSinkScores.Block.transport (model rest) a t rt
  exact ⟨relabel names t, concatenate_prefix (body := body) (offset := 90) (count := 230) front moved,
    ⟨⟨keep moved (by decide +kernel) p.tokens, keep moved (by decide +kernel) p.queryProjection,
       keep moved (by decide +kernel) p.queryGamma, keep moved (by decide +kernel) p.queryHeads,
       keep moved (by decide +kernel) p.keyProjection, keep moved (by decide +kernel) p.keyGamma,
       keep moved (by decide +kernel) p.keyHeads, keep moved (by decide +kernel) p.outputWeights⟩,
     keep moved (by decide +kernel) sink,
     target_memory (names := names) (by decide +kernel) score.scores,
     target_memory (names := names) (by decide +kernel) score.values,
     target_memory (names := names) (by decide +kernel) score.query,
     target_memory (names := names) (by decide +kernel) score.keys,
     target_memory (names := names) (by decide +kernel) score.normalizedKey,
     target_memory (names := names) (by decide +kernel) score.firstQuery,
     target_memory (names := names) (by decide +kernel) score.firstKey,
     target_memory (names := names) (by decide +kernel) score.queryRaw,
     target_memory (names := names) (by decide +kernel) score.keyRaw,
     target_memory (names := names) (by decide +kernel) score.queryInverse,
     target_memory (names := names) (by decide +kernel) score.keyInverse⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateFront
