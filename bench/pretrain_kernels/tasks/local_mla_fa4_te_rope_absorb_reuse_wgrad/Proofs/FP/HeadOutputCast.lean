import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidateCasts
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.HeadOutputCast

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp headLane32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_dx.CandidateGradientCastPass (port)
open local_mla_fa4_absorb_dx.CandidateGradientFirstCasts (Stage)
open local_mla_fa4_absorb_lseonly_dx
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_reuse_wgrad
open local_mla_fa4_absorb_reuse_wgrad.CandidateCasts (offset headPort WideZero)
open OutputCastsSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 14000000

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (heads : ForwardHeadValues.Output s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq + 20) 5) s t ∧
      WideZero t (headPort seq) := by
  let names := CandidateOutputCastSource.names
  obtain ⟨t, ran, found⟩ := CandidateHeadCast.execute rest seq (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) heads)
  have trace : Trace (backend rest) limits (slice targetBody (offset seq + 20) 5) s (relabel names t) := by
    cases seq
    · exact CandidateOutputCastSource.First.transport (backend rest) s t ran
    · exact CandidateOutputCastSource.Second.transport (backend rest) s t ran
  exact ⟨relabel names t, trace, target_memory (names := names) rfl found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.HeadOutputCast
