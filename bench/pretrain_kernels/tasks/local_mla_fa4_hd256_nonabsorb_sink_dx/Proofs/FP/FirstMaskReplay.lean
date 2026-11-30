import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.PrefixSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ProjectionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.CandidateFirstScores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.FirstMaskReplay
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
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores (runScoreCandidate55)

theorem carry {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M WitnessInput.bounds code s t) (wide : ProjectionWords.Wide s)
    (frame : (["input0", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_6", "candidate_vto_copy_14", "candidate_vto_copy_18", "candidate_vrsqrt", "candidate_vto_copy_20", "candidate_vrsqrt_1", "candidate_vbmm_1", "candidate_vcat_2", "candidate_vcat_3", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23"] : List RegionName).all
        (fun port => code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids port)) = Bool.true) :
    ProjectionWords.Wide t := by
  have quiet := List.all_eq_true.mp frame
  exact ⟨⟨keep ran (quiet _ (by decide +kernel)) wide.prepared.tokens,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.queryWeights,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.queryNorm,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.queryHeads,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.keyWeights,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.keyNorm,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.keyHeads,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.outputWeights,
    keep ran (quiet _ (by decide +kernel)) wide.prepared.sinkLogits⟩, ⟨keep ran (quiet _ (by decide +kernel)) wide.raw.queryRaw,
    keep ran (quiet _ (by decide +kernel)) wide.raw.queryInverse,
    keep ran (quiet _ (by decide +kernel)) wide.raw.keyRaw,
    keep ran (quiet _ (by decide +kernel)) wide.raw.keyInverse⟩, keep ran (quiet _ (by decide +kernel)) wide.values,
    keep ran (quiet _ (by decide +kernel)) wide.queryHeads,
    keep ran (quiet _ (by decide +kernel)) wide.keyHeads,
    keep ran (quiet _ (by decide +kernel)) wide.normalizedKey,
    keep ran (quiet _ (by decide +kernel)) wide.firstQuery,
    keep ran (quiet _ (by decide +kernel)) wide.firstKey⟩

theorem execute (rest : Algebra Word) (s : State Word) (wide : ProjectionWords.Wide s) :
    ∃ t, Trace (model rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop 294).take 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := PrefixSource.names
  let seed := relabel names.symm s
  let b := PrefixSource.former
  let cfg := witnessRest (literalRest rest)
  obtain ⟨a, dot, _, scores⟩ := runScoreCandidate55 cfg b seed
    (source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel) wide.firstQuery)
    (source_memory (names := names) (source := "candidate_vto_copy_23") (by decide +kernel) wide.firstKey)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, mask, masked, _⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.FirstMask.execute rest a scores
  have checked := PrefixSource.Scores.transport (model rest) s t (pin (dot.concat mask) (by rfl))
  exact ⟨_, checked, target_memory (names := names) (source := "candidate_vmasked_fill_2") (by decide +kernel) masked⟩

#axiomsClean carry
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.FirstMaskReplay
