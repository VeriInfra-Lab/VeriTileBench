import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Capacities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource.RotaryGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding0 :
    ProgramCorrespondence names (slice donorBody 687 17) (slice targetBody 779 17) := by
  prove_gradient_correspondence

theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 687 17) := by
  prove_bound_transfer capacity

theorem binding1 :
    ProgramCorrespondence names (slice donorBody 704 17) (slice targetBody 796 17) := by
  prove_gradient_correspondence

theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 704 17) := by
  prove_bound_transfer capacity

theorem binding2 :
    ProgramCorrespondence names (slice donorBody 721 17) (slice targetBody 813 17) := by
  prove_gradient_correspondence

theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 721 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource.RotaryGradient
