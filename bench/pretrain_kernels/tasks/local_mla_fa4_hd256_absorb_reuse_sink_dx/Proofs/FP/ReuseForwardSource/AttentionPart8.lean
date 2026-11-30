import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Capacities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource.Attention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding21 :
    ProgramCorrespondence names (slice donorBody 357 17) (slice targetBody 357 17) := by
  prove_reduction_correspondence

theorem bounds21 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 357 17) := by
  prove_bound_transfer capacity

theorem binding22 :
    ProgramCorrespondence names (slice donorBody 374 17) (slice targetBody 374 17) := by
  prove_reduction_correspondence

theorem bounds22 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 374 17) := by
  prove_bound_transfer capacity

theorem binding23 :
    ProgramCorrespondence names (slice donorBody 391 17) (slice targetBody 391 17) := by
  prove_reduction_correspondence

theorem bounds23 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 391 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource.Attention
