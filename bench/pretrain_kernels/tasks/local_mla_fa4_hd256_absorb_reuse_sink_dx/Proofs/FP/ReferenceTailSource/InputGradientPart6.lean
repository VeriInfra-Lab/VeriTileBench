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

theorem binding15 :
    ProgramCorrespondence names (slice donorBody 618 17) (slice targetBody 638 17) := by
  prove_reduction_correspondence

theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 618 17) := by
  prove_bound_transfer capacity

theorem binding16 :
    ProgramCorrespondence names (slice donorBody 635 17) (slice targetBody 655 17) := by
  prove_reduction_correspondence

theorem bounds16 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 635 17) := by
  prove_bound_transfer capacity

theorem binding17 :
    ProgramCorrespondence names (slice donorBody 652 10) (slice targetBody 672 10) := by
  prove_reduction_correspondence

theorem bounds17 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 652 10) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient
