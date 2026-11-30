import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Capacities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart4
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart5
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart6
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart7
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart8
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart9
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.AttentionPart10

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

private theorem donorBody_layout :
    slice donorBody 0 17 ++ (slice donorBody 17 17 ++ (slice donorBody 34 17 ++ (slice donorBody 51 17 ++ (slice donorBody 68 17 ++ (slice donorBody 85 17 ++ (slice donorBody 102 17 ++ (slice donorBody 119 17 ++ (slice donorBody 136 17 ++ (slice donorBody 153 17 ++ (slice donorBody 170 17 ++ (slice donorBody 187 17 ++ (slice donorBody 204 17 ++ (slice donorBody 221 17 ++ (slice donorBody 238 17 ++ (slice donorBody 255 17 ++ (slice donorBody 272 17 ++ (slice donorBody 289 17 ++ (slice donorBody 306 17 ++ (slice donorBody 323 17 ++ (slice donorBody 340 17 ++ (slice donorBody 357 17 ++ (slice donorBody 374 17 ++ (slice donorBody 391 17 ++ (slice donorBody 408 17 ++ (slice donorBody 425 17 ++ (slice donorBody 442 17 ++ (slice donorBody 459 17 ++ (slice donorBody 476 2)))))))))))))))))))))))))))) = slice donorBody 0 478 := rfl

private theorem targetBody_layout :
    slice targetBody 0 17 ++ (slice targetBody 17 17 ++ (slice targetBody 34 17 ++ (slice targetBody 51 17 ++ (slice targetBody 68 17 ++ (slice targetBody 85 17 ++ (slice targetBody 102 17 ++ (slice targetBody 119 17 ++ (slice targetBody 136 17 ++ (slice targetBody 153 17 ++ (slice targetBody 170 17 ++ (slice targetBody 187 17 ++ (slice targetBody 204 17 ++ (slice targetBody 221 17 ++ (slice targetBody 238 17 ++ (slice targetBody 255 17 ++ (slice targetBody 272 17 ++ (slice targetBody 289 17 ++ (slice targetBody 306 17 ++ (slice targetBody 323 17 ++ (slice targetBody 340 17 ++ (slice targetBody 357 17 ++ (slice targetBody 374 17 ++ (slice targetBody 391 17 ++ (slice targetBody 408 17 ++ (slice targetBody 425 17 ++ (slice targetBody 442 17 ++ (slice targetBody 459 17 ++ (slice targetBody 476 2)))))))))))))))))))))))))))) = slice targetBody 0 478 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 0 478) (slice targetBody 0 478) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 (join binding15 (join binding16 (join binding17 (join binding18 (join binding19 (join binding20 (join binding21 (join binding22 (join binding23 (join binding24 (join binding25 (join binding26 (join binding27 binding28))))))))))))))))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 478) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (append (bounds17 M) (append (bounds18 M) (append (bounds19 M) (append (bounds20 M) (append (bounds21 M) (append (bounds22 M) (append (bounds23 M) (append (bounds24 M) (append (bounds25 M) (append (bounds26 M) (append (bounds27 M) (bounds28 M)))))))))))))))))))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 0 478) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 0 478) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource.Attention
