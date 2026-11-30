import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Capacities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.RotaryGradientPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.RotaryGradientPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.RotaryGradientPart3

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

private theorem donorBody_layout :
    slice donorBody 687 17 ++ (slice donorBody 704 17 ++ (slice donorBody 721 17 ++ (slice donorBody 738 17 ++ (slice donorBody 755 17 ++ (slice donorBody 772 17 ++ (slice donorBody 789 17 ++ (slice donorBody 806 5))))))) = slice donorBody 687 124 := rfl

private theorem targetBody_layout :
    slice targetBody 779 17 ++ (slice targetBody 796 17 ++ (slice targetBody 813 17 ++ (slice targetBody 830 17 ++ (slice targetBody 847 17 ++ (slice targetBody 864 17 ++ (slice targetBody 881 17 ++ (slice targetBody 898 5))))))) = slice targetBody 779 124 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 687 124) (slice targetBody 779 124) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 binding7)))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 687 124) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (bounds7 M))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 687 124) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 779 124) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource.RotaryGradient
