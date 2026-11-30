import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateFirstBackwardSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateFirstBackwardSource.Adjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateFirstBackwardSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 451 17) (slice targetBody 513 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 451 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 468 17) (slice targetBody 530 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 468 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 485 17) (slice targetBody 547 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 485 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 502 17) (slice targetBody 564 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 502 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 519 17) (slice targetBody 581 17) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 519 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 536 13) (slice targetBody 598 13) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 536 13) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 451 17 ++ (slice donorBody 468 17 ++ (slice donorBody 485 17 ++ (slice donorBody 502 17 ++ (slice donorBody 519 17 ++ (slice donorBody 536 13))))) = slice donorBody 451 98 := rfl

private theorem targetBody_layout :
    slice targetBody 513 17 ++ (slice targetBody 530 17 ++ (slice targetBody 547 17 ++ (slice targetBody 564 17 ++ (slice targetBody 581 17 ++ (slice targetBody 598 13))))) = slice targetBody 513 98 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 451 98) (slice targetBody 513 98) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 451 98) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 451 98) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 513 98) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateFirstBackwardSource.Adjoint
