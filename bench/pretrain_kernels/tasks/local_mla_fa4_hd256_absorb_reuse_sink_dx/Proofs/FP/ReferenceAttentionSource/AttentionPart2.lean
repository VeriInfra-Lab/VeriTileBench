import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Attention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding3 :
    ProgramCorrespondence names (slice donorBody 150 17) (slice targetBody 150 17) := by
  prove_reduction_correspondence

theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 150 17) := by
  prove_bound_transfer capacity

theorem binding4 :
    ProgramCorrespondence names (slice donorBody 167 17) (slice targetBody 167 17) := by
  prove_reduction_correspondence

theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 167 17) := by
  prove_bound_transfer capacity

theorem binding5 :
    ProgramCorrespondence names (slice donorBody 184 17) (slice targetBody 184 17) := by
  prove_reduction_correspondence

theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 184 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Attention
