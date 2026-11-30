import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Capacities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.NormalizationGradientPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.NormalizationGradientPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.NormalizationGradientPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.NormalizationGradientPart4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource.NormalizationGradient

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
    slice donorBody 811 17 ++ (slice donorBody 828 17 ++ (slice donorBody 845 17 ++ (slice donorBody 862 17 ++ (slice donorBody 879 17 ++ (slice donorBody 896 17 ++ (slice donorBody 913 17 ++ (slice donorBody 930 17 ++ (slice donorBody 947 17 ++ (slice donorBody 964 17 ++ (slice donorBody 981 1)))))))))) = slice donorBody 811 171 := rfl

private theorem targetBody_layout :
    slice targetBody 903 17 ++ (slice targetBody 920 17 ++ (slice targetBody 937 17 ++ (slice targetBody 954 17 ++ (slice targetBody 971 17 ++ (slice targetBody 988 17 ++ (slice targetBody 1005 17 ++ (slice targetBody 1022 17 ++ (slice targetBody 1039 17 ++ (slice targetBody 1056 17 ++ (slice targetBody 1073 1)))))))))) = slice targetBody 903 171 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 811 171) (slice targetBody 903 171) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 binding10))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 811 171) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (bounds10 M)))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 811 171) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 903 171) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource.NormalizationGradient
