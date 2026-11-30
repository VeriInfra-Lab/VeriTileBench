import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceTailSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceTailSource.Output

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceTailSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 583 17) (slice targetBody 603 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 583 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 600 17) (slice targetBody 620 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 600 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 617 17) (slice targetBody 637 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 617 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 634 17) (slice targetBody 654 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 634 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 651 17) (slice targetBody 671 17) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 651 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 668 3) (slice targetBody 688 3) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 668 3) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 583 17 ++ (slice donorBody 600 17 ++ (slice donorBody 617 17 ++ (slice donorBody 634 17 ++ (slice donorBody 651 17 ++ (slice donorBody 668 3))))) = slice donorBody 583 88 := rfl

private theorem targetBody_layout :
    slice targetBody 603 17 ++ (slice targetBody 620 17 ++ (slice targetBody 637 17 ++ (slice targetBody 654 17 ++ (slice targetBody 671 17 ++ (slice targetBody 688 3))))) = slice targetBody 603 88 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 583 88) (slice targetBody 603 88) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 583 88) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 583 88) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 603 88) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceTailSource.Output
