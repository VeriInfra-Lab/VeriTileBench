import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateProjections
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.ReuseProjectionSource.Readout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateProjections

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReuseProjectionSource (targetBody limits names slice)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

abbrev OriginalSetup := local_mla_fa4_absorb_reuse_dx.CandidatePreparation.Setup
abbrev Ready := local_mla_fa4_absorb_reuse_dx.CandidateProjections.Ready
abbrev Previous := local_mla_fa4_absorb_reuse_dx.CandidateProjections.Previous

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : CandidatePreparation.Setup s)
    (cotangent : Previous s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 462 26) s t ∧ Ready t := by
  let seed := relabel names.symm s
  have prepared : OriginalSetup seed :=
    ⟨source_memory (names := names) (by decide +kernel) inputs.queryHeads,
      source_memory (names := names) (by decide +kernel) inputs.queryRotary,
      source_memory (names := names) (by decide +kernel) inputs.latentKey,
      source_memory (names := names) (by decide +kernel) inputs.rawKey,
      source_memory (names := names) (by decide +kernel) inputs.keyRotary,
      source_memory (names := names) (by decide +kernel) inputs.keyWeight,
      source_memory (names := names) (by decide +kernel) inputs.outputWeight⟩
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_reuse_dx.CandidateProjections.execute rest
    seed prepared (source_memory (names := names) (by decide +kernel) cotangent)
  exact ⟨relabel names t, ReuseProjectionSource.Readout.transport (backend rest) s t ran,
    ⟨target_memory (names := names) (by decide +kernel) words.query,
      target_memory (names := names) (by decide +kernel) words.key,
      target_memory (names := names) (by decide +kernel) words.upstream,
      target_memory (names := names) (by decide +kernel) words.value⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateProjections
