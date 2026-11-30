import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.ReferenceFrontSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceFrontSource.Projection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceFrontSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 89 17) (slice targetBody 89 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 89 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 106 17) (slice targetBody 106 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 106 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 123 17) (slice targetBody 123 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 123 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 140 17) (slice targetBody 140 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 140 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 157 17) (slice targetBody 157 17) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 157 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 174 17) (slice targetBody 174 17) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 174 17) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 191 9) (slice targetBody 191 9) := by
  prove_gradient_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 191 9) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 89 17 ++ (slice donorBody 106 17 ++ (slice donorBody 123 17 ++ (slice donorBody 140 17 ++ (slice donorBody 157 17 ++ (slice donorBody 174 17 ++ (slice donorBody 191 9)))))) = slice donorBody 89 111 := rfl

private theorem targetBody_layout :
    slice targetBody 89 17 ++ (slice targetBody 106 17 ++ (slice targetBody 123 17 ++ (slice targetBody 140 17 ++ (slice targetBody 157 17 ++ (slice targetBody 174 17 ++ (slice targetBody 191 9)))))) = slice targetBody 89 111 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 89 111) (slice targetBody 89 111) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 binding6))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 89 111) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (bounds6 M)))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 89 111) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 89 111) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_wgrad.ReferenceFrontSource.Projection
