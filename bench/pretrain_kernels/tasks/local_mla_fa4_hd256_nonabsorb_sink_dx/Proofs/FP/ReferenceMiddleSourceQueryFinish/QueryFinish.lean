import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceMiddleSourceQueryFinish.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceMiddleSourceQueryFinish.QueryFinish

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceMiddleSourceQueryFinish

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 575 17) (slice targetBody 595 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 575 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 592 17) (slice targetBody 612 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 592 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 609 17) (slice targetBody 629 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 609 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 626 17) (slice targetBody 646 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 626 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 643 17) (slice targetBody 663 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 643 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 660 11) (slice targetBody 680 11) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 660 11) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 575 17 ++ (slice donorBody 592 17 ++ (slice donorBody 609 17 ++ (slice donorBody 626 17 ++ (slice donorBody 643 17 ++ (slice donorBody 660 11))))) = slice donorBody 575 96 := rfl

private theorem targetBody_layout :
    slice targetBody 595 17 ++ (slice targetBody 612 17 ++ (slice targetBody 629 17 ++ (slice targetBody 646 17 ++ (slice targetBody 663 17 ++ (slice targetBody 680 11))))) = slice targetBody 595 96 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 575 96) (slice targetBody 595 96) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 575 96) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 575 96) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 595 96) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceMiddleSourceQueryFinish.QueryFinish
