import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding9 :
    ProgramCorrespondence names (slice donorBody 516 17) (slice targetBody 536 17) := by
  prove_reduction_correspondence

theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 516 17) := by
  prove_bound_transfer capacity

theorem binding10 :
    ProgramCorrespondence names (slice donorBody 533 17) (slice targetBody 553 17) := by
  prove_reduction_correspondence

theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 533 17) := by
  prove_bound_transfer capacity

theorem binding11 :
    ProgramCorrespondence names (slice donorBody 550 17) (slice targetBody 570 17) := by
  prove_reduction_correspondence

theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 550 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient
