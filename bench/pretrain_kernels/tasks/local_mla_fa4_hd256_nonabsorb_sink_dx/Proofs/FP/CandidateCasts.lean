import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.PrefixSource.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_dx.Proofs.FP.CandidateProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateCasts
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

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (model rest) WitnessInput.bounds (Kernels.candidate.surfaceBody.take 90) (job.initial WitnessInput.sample) t ∧
      Prepared "candidate_" t := by
  let names := PrefixSource.names
  let s := job.initial WitnessInput.sample
  have inputs : Input s := by
    constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)
  have seed : Input (relabel names.symm s) :=
    ⟨(source_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) inputs.tokens),
     (source_memory (names := names) (source := "parameter0") (target := "parameter0") (by decide +kernel) inputs.queryProjection),
     (source_memory (names := names) (source := "parameter1") (target := "parameter1") (by decide +kernel) inputs.queryBias),
     (source_memory (names := names) (source := "parameter2") (target := "parameter2") (by decide +kernel) inputs.queryHeads),
     (source_memory (names := names) (source := "parameter3") (target := "parameter3") (by decide +kernel) inputs.keyProjection),
     (source_memory (names := names) (source := "parameter4") (target := "parameter4") (by decide +kernel) inputs.keyBias),
     (source_memory (names := names) (source := "parameter5") (target := "parameter5") (by decide +kernel) inputs.keyHeads),
     (source_memory (names := names) (source := "parameter6") (target := "parameter6") (by decide +kernel) inputs.outputWeights),
     (source_memory (names := names) (source := "parameter7") (target := "parameter7") (by decide +kernel) inputs.sinkLogits)⟩
  obtain ⟨t, ran, data⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix.candidate_prepares rest _ seed
  have checked := PrefixSource.Casts.transport (model rest) s t ran
  exact ⟨_, checked, (target_memory (names := names) (source := "input0") (target := "input0") (by decide +kernel) data.tokens),
    (target_memory (names := names) (source := "candidate_vto_copy") (target := "candidate_vto_copy") (by decide +kernel) data.queryWeights),
    (target_memory (names := names) (source := "candidate_vto_copy_1") (target := "candidate_vto_copy_1") (by decide +kernel) data.queryNorm),
    (target_memory (names := names) (source := "candidate_vto_copy_2") (target := "candidate_vto_copy_2") (by decide +kernel) data.queryHeads),
    (target_memory (names := names) (source := "candidate_vto_copy_3") (target := "candidate_vto_copy_3") (by decide +kernel) data.keyWeights),
    (target_memory (names := names) (source := "candidate_vto_copy_4") (target := "candidate_vto_copy_4") (by decide +kernel) data.keyNorm),
    (target_memory (names := names) (source := "candidate_vto_copy_5") (target := "candidate_vto_copy_5") (by decide +kernel) data.keyHeads),
    (target_memory (names := names) (source := "candidate_vto_copy_6") (target := "candidate_vto_copy_6") (by decide +kernel) data.outputWeights),
    (target_memory (names := names) (source := "candidate_vto_copy_14") (target := "candidate_vto_copy_14") (by decide +kernel) data.sinkLogits)⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.CandidateCasts
