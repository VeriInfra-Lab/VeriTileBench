import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradientPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradientPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradientPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradientPart4
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradientPart5
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradientPart6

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

private theorem donorBody_layout :
    slice donorBody 363 17 ++ (slice donorBody 380 17 ++ (slice donorBody 397 17 ++ (slice donorBody 414 17 ++ (slice donorBody 431 17 ++ (slice donorBody 448 17 ++ (slice donorBody 465 17 ++ (slice donorBody 482 17 ++ (slice donorBody 499 17 ++ (slice donorBody 516 17 ++ (slice donorBody 533 17 ++ (slice donorBody 550 17 ++ (slice donorBody 567 17 ++ (slice donorBody 584 17 ++ (slice donorBody 601 17 ++ (slice donorBody 618 17 ++ (slice donorBody 635 17 ++ (slice donorBody 652 10))))))))))))))))) = slice donorBody 363 299 := rfl

private theorem targetBody_layout :
    slice targetBody 383 17 ++ (slice targetBody 400 17 ++ (slice targetBody 417 17 ++ (slice targetBody 434 17 ++ (slice targetBody 451 17 ++ (slice targetBody 468 17 ++ (slice targetBody 485 17 ++ (slice targetBody 502 17 ++ (slice targetBody 519 17 ++ (slice targetBody 536 17 ++ (slice targetBody 553 17 ++ (slice targetBody 570 17 ++ (slice targetBody 587 17 ++ (slice targetBody 604 17 ++ (slice targetBody 621 17 ++ (slice targetBody 638 17 ++ (slice targetBody 655 17 ++ (slice targetBody 672 10))))))))))))))))) = slice targetBody 383 299 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 363 299) (slice targetBody 383 299) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 (join binding15 (join binding16 binding17)))))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 363 299) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (bounds17 M))))))))))))))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 363 299) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 383 299) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient
