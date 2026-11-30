import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparedScores.CandidateFirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.ScorePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.CandidateScoreExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev preparationNames := CandidatePreparationSource.names
private abbrev attentionNames := CandidateFrontSource.names

structure Ready (s : State Word) : Prop where
  score : local_mla_fa4_hd256_nonabsorb_sink_dsink.CandidateScoreExecution.Ready (relabel attentionNames.symm s)
  firstQuery : MemoryAs s "candidate_vto_copy_23" 262144
    (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  normalizedKey : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => bf one16)

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (model rest) limits (body.take 320) s t ∧ Ready t := by
  obtain ⟨a, initial, prepared⟩ := CandidatePreparation.execute rest s input
  obtain ⟨b, ran, view, values, q, k, scores, wideQuery, gain⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_fwd.PreparedContinuation.CandidateFirstScores.ready
      rest (relabel preparationNames.symm a) prepared
  let t := relabel preparationNames b
  have after := CandidatePreparationSource.ScorePreparation.transport (model rest) a b ran
  refine ⟨t, concatenate_prefix (body := body) (offset := 90) (count := 230) initial after, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨source_memory (names := attentionNames) (source := "candidate_vto_copy_18") (target := "candidate_vto_copy_14")
          (by decide +kernel) (target_memory (names := preparationNames)
            (source := "candidate_vto_copy_14") (target := "candidate_vto_copy_14") (by decide +kernel) view.sinkLogits),
        source_memory (names := attentionNames) (source := "candidate_vmasked_fill_2") (target := "candidate_vmasked_fill_2")
          (by decide +kernel) (target_memory (names := preparationNames)
            (source := "candidate_vmasked_fill_2") (target := "candidate_vmasked_fill_2") (by decide +kernel) scores),
        source_memory (names := attentionNames) (source := "candidate_vbmm_1") (target := "candidate_vbmm_1")
          (by decide +kernel) (target_memory (names := preparationNames)
            (source := "candidate_vbmm_1") (target := "candidate_vbmm_1") (by decide +kernel) values),
        source_memory (names := attentionNames) (source := "candidate_vcat_2") (target := "candidate_vcat_2")
          (by decide +kernel) (target_memory (names := preparationNames)
            (source := "candidate_vcat_2") (target := "candidate_vcat_2") (by decide +kernel) q),
        source_memory (names := attentionNames) (source := "candidate_vcat_3") (target := "candidate_vcat_3")
          (by decide +kernel) (target_memory (names := preparationNames)
            (source := "candidate_vcat_3") (target := "candidate_vcat_3") (by decide +kernel) k),
        source_memory (names := attentionNames) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6")
          (by decide +kernel) (target_memory (names := preparationNames)
            (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6") (by decide +kernel) view.outputWeights)⟩

  · exact target_memory (names := preparationNames) (source := "candidate_vto_copy_22")
      (target := "candidate_vto_copy_23") (by decide +kernel) wideQuery
  · exact target_memory (names := preparationNames) (source := "candidate_vto_copy_21")
      (target := "candidate_vto_copy_22") (by decide +kernel) gain

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateScores
