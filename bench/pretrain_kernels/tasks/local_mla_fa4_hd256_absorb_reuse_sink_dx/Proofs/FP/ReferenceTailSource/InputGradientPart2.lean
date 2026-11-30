import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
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

theorem binding3 :
    ProgramCorrespondence names (slice donorBody 414 17) (slice targetBody 434 17) := by
  prove_gradient_correspondence

theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 414 17) := by
  prove_bound_transfer capacity

theorem binding4 :
    ProgramCorrespondence names (slice donorBody 431 17) (slice targetBody 451 17) := by
  prove_gradient_correspondence

theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 431 17) := by
  prove_bound_transfer capacity

theorem binding5 :
    ProgramCorrespondence names (slice donorBody 448 17) (slice targetBody 468 17) := by
  prove_gradient_correspondence

theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 448 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient
