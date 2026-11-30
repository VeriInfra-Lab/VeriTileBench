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

theorem binding12 :
    ProgramCorrespondence names (slice donorBody 204 17) (slice targetBody 204 17) := by
  prove_reduction_correspondence

theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 204 17) := by
  prove_bound_transfer capacity

theorem binding13 :
    ProgramCorrespondence names (slice donorBody 221 17) (slice targetBody 221 17) := by
  prove_reduction_correspondence

theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 221 17) := by
  prove_bound_transfer capacity

theorem binding14 :
    ProgramCorrespondence names (slice donorBody 238 17) (slice targetBody 238 17) := by
  prove_reduction_correspondence

theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 238 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource.Attention
