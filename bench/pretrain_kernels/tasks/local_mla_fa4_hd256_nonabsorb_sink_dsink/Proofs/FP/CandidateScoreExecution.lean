import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateFirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateScoreExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
  (source_memory target_memory)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev names := CandidateSource.names

structure Ready (s : State Word) : Prop where
  sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)
  scores : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i))
  values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
  keys : MemoryAs s "candidate_vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)

private theorem input_source {s : State Word} (input : ProjectionPrefix.Input s) :
    ProjectionPrefix.Input (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.tokens,
   source_memory (names := names) (by decide +kernel) input.queryProjection,
   source_memory (names := names) (by decide +kernel) input.queryBias,
   source_memory (names := names) (by decide +kernel) input.queryHeads,
   source_memory (names := names) (by decide +kernel) input.keyProjection,
   source_memory (names := names) (by decide +kernel) input.keyBias,
   source_memory (names := names) (by decide +kernel) input.keyHeads,
   source_memory (names := names) (by decide +kernel) input.outputWeights,
   source_memory (names := names) (by decide +kernel) input.sinkLogits⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (SinkPreparation.model rest) WitnessInput.bounds (Kernels.candidate.surfaceBody.take 320) s t ∧
      Ready t := by
  obtain ⟨t, ran, projected, values, q, k, scores⟩ :=
    CandidateFirstScores.ready rest (relabel names.symm s) (input_source input)
  exact ⟨relabel names t, CandidateSource.transport (SinkPreparation.model rest) s t ran,
    ⟨target_memory (names := names) (by decide +kernel) projected.sinkLogits,
     target_memory (names := names) (by decide +kernel) scores,
     target_memory (names := names) (by decide +kernel) values,
     target_memory (names := names) (by decide +kernel) q,
     target_memory (names := names) (by decide +kernel) k,
     target_memory (names := names) (by decide +kernel) projected.outputWeights⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateScoreExecution
