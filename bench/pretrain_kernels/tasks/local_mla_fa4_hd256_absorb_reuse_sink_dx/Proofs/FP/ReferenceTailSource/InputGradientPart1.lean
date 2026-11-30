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

theorem binding0 :
    ProgramCorrespondence names (slice donorBody 363 17) (slice targetBody 383 17) := by
  prove_gradient_correspondence

theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 363 17) := by
  prove_bound_transfer capacity

theorem binding1 :
    ProgramCorrespondence names (slice donorBody 380 17) (slice targetBody 400 17) := by
  prove_gradient_correspondence

theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 380 17) := by
  prove_bound_transfer capacity

theorem binding2 :
    ProgramCorrespondence names (slice donorBody 397 17) (slice targetBody 417 17) := by
  prove_gradient_correspondence

theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 397 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient
