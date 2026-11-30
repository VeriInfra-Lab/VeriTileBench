import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource.Forward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding6 :
    ProgramCorrespondence names (slice donorBody 368 17) (slice targetBody 368 17) := by
  prove_reduction_correspondence

theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 368 17) := by
  prove_bound_transfer capacity

theorem binding7 :
    ProgramCorrespondence names (slice donorBody 385 17) (slice targetBody 385 17) := by
  prove_reduction_correspondence

theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 385 17) := by
  prove_bound_transfer capacity

theorem binding8 :
    ProgramCorrespondence names (slice donorBody 402 17) (slice targetBody 402 17) := by
  prove_reduction_correspondence

theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 402 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource.Forward
