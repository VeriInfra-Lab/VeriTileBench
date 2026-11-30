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

theorem binding15 :
    ProgramCorrespondence names (slice donorBody 255 17) (slice targetBody 255 17) := by
  prove_reduction_correspondence

theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 255 17) := by
  prove_bound_transfer capacity

theorem binding16 :
    ProgramCorrespondence names (slice donorBody 272 17) (slice targetBody 272 17) := by
  prove_reduction_correspondence

theorem bounds16 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 272 17) := by
  prove_bound_transfer capacity

theorem binding17 :
    ProgramCorrespondence names (slice donorBody 289 17) (slice targetBody 289 17) := by
  prove_reduction_correspondence

theorem bounds17 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 289 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource.Attention
