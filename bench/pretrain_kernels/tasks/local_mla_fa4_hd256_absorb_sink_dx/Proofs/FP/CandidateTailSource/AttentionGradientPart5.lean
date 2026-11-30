import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Capacities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource.AttentionGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding12 :
    ProgramCorrespondence names (slice donorBody 630 17) (slice targetBody 660 17) := by
  prove_reduction_correspondence

theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 630 17) := by
  prove_bound_transfer capacity

theorem binding13 :
    ProgramCorrespondence names (slice donorBody 647 17) (slice targetBody 677 17) := by
  prove_reduction_correspondence

theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 647 17) := by
  prove_bound_transfer capacity

theorem binding14 :
    ProgramCorrespondence names (slice donorBody 664 17) (slice targetBody 694 17) := by
  prove_reduction_correspondence

theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 664 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource.AttentionGradient
