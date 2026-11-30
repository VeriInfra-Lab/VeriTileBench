import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseMidSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseMidSource.FirstGradientPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseMidSource.FirstGradientPart2

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseMidSource.FirstGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseMidSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem donorBody_layout :
    slice donorBody 451 17 ++ (slice donorBody 468 17 ++ (slice donorBody 485 17 ++ (slice donorBody 502 17 ++ (slice donorBody 519 17 ++ (slice donorBody 536 13))))) = slice donorBody 451 98 := rfl

private theorem targetBody_layout :
    slice targetBody 543 17 ++ (slice targetBody 560 17 ++ (slice targetBody 577 17 ++ (slice targetBody 594 17 ++ (slice targetBody 611 17 ++ (slice targetBody 628 13))))) = slice targetBody 543 98 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 451 98) (slice targetBody 543 98) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 451 98) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 451 98) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 543 98) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseMidSource.FirstGradient
