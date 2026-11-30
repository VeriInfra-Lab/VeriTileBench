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

theorem binding9 :
    ProgramCorrespondence names (slice donorBody 419 17) (slice targetBody 419 17) := by
  prove_reduction_correspondence

theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 419 17) := by
  prove_bound_transfer capacity

theorem binding10 :
    ProgramCorrespondence names (slice donorBody 436 17) (slice targetBody 436 17) := by
  prove_reduction_correspondence

theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 436 17) := by
  prove_bound_transfer capacity

theorem binding11 :
    ProgramCorrespondence names (slice donorBody 453 3) (slice targetBody 453 3) := by
  prove_reduction_correspondence

theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 453 3) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource.Forward
