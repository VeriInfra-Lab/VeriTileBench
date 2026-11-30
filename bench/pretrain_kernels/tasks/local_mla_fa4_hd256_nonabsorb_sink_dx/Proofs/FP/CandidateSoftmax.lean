import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.FirstMaskReplay
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SinkAttentionSource.Normalization
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.AttentionContinuation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateSoftmax
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp queryWord keyWord one16 sixteen16 sixteen32 inverse16 headLane headLane32 witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input Prepared)
open local_mla_fa4_hd256_nonabsorb_wgrad.CandidateFirstPass (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 14000000
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateProbabilityCasts (Weights)
structure Ready (s : State Word) : Prop where
  wide : ProjectionWords.Wide s
  earlier : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell
  later : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell
  earlierWeights : Weights s "candidate_vto_copy_25"
  laterWeights : Weights s "candidate_vto_copy_29"
  upstream : MemoryAs s "candidate_vmm_4" 524288 (fun _ => bf plus16)
  secondQuery : MemoryAs s "candidate_vto_copy_26" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))
  secondKey : MemoryAs s "candidate_vto_copy_27" 262144 (fun i => fp (headLane32 Bool.false (decide (i % 256 = 0))))

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (model rest) WitnessInput.bounds (Kernels.candidate.surfaceBody.take 416) (job.initial WitnessInput.sample) t ∧ Ready t := by
  obtain ⟨a, casts, input⟩ := CandidateCasts.execute rest job
  obtain ⟨b, projections, raw⟩ := ProjectionWords.execute rest a input
  obtain ⟨c, scores, score⟩ := FirstMaskReplay.execute rest b raw
  have wide := FirstMaskReplay.carry scores raw (by decide +kernel)
  have front := casts.concat (projections.concat scores)
  let names := SinkAttentionSource.names
  let inner := local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateFrontSource.names
  let seed := relabel names.symm c
  have saved : local_mla_fa4_hd256_nonabsorb_sink_wgrad.AttentionContinuation.Scores seed := by
    refine ⟨⟨source_memory (names := inner) (source := "candidate_vto_copy_18") (target := "candidate_vto_copy_14") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy_14") (by decide +kernel) wide.prepared.sinkLogits),
      source_memory (names := inner) (source := "candidate_vmasked_fill_2") (target := "candidate_vmasked_fill_2") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vmasked_fill_2") (by decide +kernel) score),
      source_memory (names := inner) (source := "candidate_vbmm_1") (target := "candidate_vbmm_1") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) wide.values),
      source_memory (names := inner) (source := "candidate_vcat_2") (target := "candidate_vcat_2") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vcat_2") (by decide +kernel) wide.queryHeads),
      source_memory (names := inner) (source := "candidate_vcat_3") (target := "candidate_vcat_3") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vcat_3") (by decide +kernel) wide.keyHeads),
      source_memory (names := inner) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6") (by decide +kernel)
        (source_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel) wide.prepared.outputWeights)⟩, ?_⟩
    · exact source_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) wide.firstQuery
  obtain ⟨t, stages, out⟩ := local_mla_fa4_hd256_nonabsorb_sink_wgrad.AttentionContinuation.execute rest seed saved
    (source_memory (names := names) (source := "input1") (by decide +kernel)
      (keep front (by decide +kernel) (WitnessInput.upstream job)))
  have finalRun := SinkAttentionSource.Normalization.transport (model rest) c t stages
  exact ⟨_, pin (front.concat finalRun) (by rfl), FirstMaskReplay.carry finalRun wide (by decide +kernel),
    target_memory (names := names) (source := "candidate_vsoftmax") (by decide +kernel) out.earlier,
    target_memory (names := names) (source := "candidate_vsoftmax_1") (by decide +kernel) out.later,
    target_memory (names := names) (source := "candidate_vto_copy_26") (by decide +kernel) out.earlierWeights,
    target_memory (names := names) (source := "candidate_vto_copy_30") (by decide +kernel) out.laterWeights,
    target_memory (names := names) (source := "candidate_vmm_4") (by decide +kernel) out.upstream,
    target_memory (names := names) (source := "candidate_vto_copy_27") (by decide +kernel) out.secondQuery,
    target_memory (names := names) (source := "candidate_vto_copy_28") (by decide +kernel) out.secondKey⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateSoftmax
