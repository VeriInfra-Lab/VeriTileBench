import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateProjectionSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateProjections

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateProjections

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateProjectionSource (slice targetBody limits names)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 9200000

abbrev DonorSetup := local_mla_fa4_absorb_reuse_dx.CandidatePreparation.Setup
abbrev DonorReady := local_mla_fa4_absorb_reuse_dx.CandidateProjections.Ready
abbrev Previous := local_mla_fa4_absorb_reuse_dx.CandidateProjections.Previous

structure Ready (s : State Word) : Prop where
  query : local_mla_fa4_absorb_reuse_dx.CandidateProjections.HeadWords s "candidate_vcat_6" Bool.true
  key : local_mla_fa4_absorb_reuse_dx.CandidateProjections.HeadWords s "candidate_vcat_7" Bool.false
  upstream : local_mla_fa4_absorb_reuse_dx.CandidateProjections.Upstream s
  value : local_mla_fa4_absorb_reuse_dx.CandidateProjections.Values s

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (data : DonorSetup (relabel names.symm s)) (input : Previous s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 492 26) s t ∧ Ready t := by
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_reuse_dx.CandidateProjections.execute rest (relabel names.symm s)
    data (source_memory (names := names) (by decide +kernel) input)
  exact ⟨relabel names t, CandidateProjectionSource.Projection.transport (backend rest) s t ran,
    ⟨target_memory (names := names) rfl words.query, target_memory (names := names) rfl words.key,
      target_memory (names := names) (by decide +kernel) words.upstream,
      target_memory (names := names) (by decide +kernel) words.value⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateProjections
