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

theorem binding6 :
    ProgramCorrespondence names (slice donorBody 528 17) (slice targetBody 558 17) := by
  prove_reduction_correspondence

theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 528 17) := by
  prove_bound_transfer capacity

theorem binding7 :
    ProgramCorrespondence names (slice donorBody 545 17) (slice targetBody 575 17) := by
  prove_reduction_correspondence

theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 545 17) := by
  prove_bound_transfer capacity

theorem binding8 :
    ProgramCorrespondence names (slice donorBody 562 17) (slice targetBody 592 17) := by
  prove_reduction_correspondence

theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 562 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource.AttentionGradient
