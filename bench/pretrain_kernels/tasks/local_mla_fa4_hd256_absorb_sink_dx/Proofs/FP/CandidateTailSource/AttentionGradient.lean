import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Capacities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradientPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradientPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradientPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradientPart4
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradientPart5
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.AttentionGradientPart6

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

private theorem donorBody_layout :
    slice donorBody 426 17 ++ (slice donorBody 443 17 ++ (slice donorBody 460 17 ++ (slice donorBody 477 17 ++ (slice donorBody 494 17 ++ (slice donorBody 511 17 ++ (slice donorBody 528 17 ++ (slice donorBody 545 17 ++ (slice donorBody 562 17 ++ (slice donorBody 579 17 ++ (slice donorBody 596 17 ++ (slice donorBody 613 17 ++ (slice donorBody 630 17 ++ (slice donorBody 647 17 ++ (slice donorBody 664 17 ++ (slice donorBody 681 6))))))))))))))) = slice donorBody 426 261 := rfl

private theorem targetBody_layout :
    slice targetBody 456 17 ++ (slice targetBody 473 17 ++ (slice targetBody 490 17 ++ (slice targetBody 507 17 ++ (slice targetBody 524 17 ++ (slice targetBody 541 17 ++ (slice targetBody 558 17 ++ (slice targetBody 575 17 ++ (slice targetBody 592 17 ++ (slice targetBody 609 17 ++ (slice targetBody 626 17 ++ (slice targetBody 643 17 ++ (slice targetBody 660 17 ++ (slice targetBody 677 17 ++ (slice targetBody 694 17 ++ (slice targetBody 711 6))))))))))))))) = slice targetBody 456 261 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 426 261) (slice targetBody 456 261) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 binding15)))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 426 261) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (bounds15 M))))))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 426 261) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 456 261) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource.AttentionGradient
