import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.SeparatedAttentionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource.Second

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 357 17) (slice targetBody 413 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 357 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 374 17) (slice targetBody 430 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 374 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 391 17) (slice targetBody 447 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 391 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 408 17) (slice targetBody 464 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 408 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 425 1) (slice targetBody 481 1) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 425 1) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 357 17 ++ (slice donorBody 374 17 ++ (slice donorBody 391 17 ++ (slice donorBody 408 17 ++ (slice donorBody 425 1)))) = slice donorBody 357 69 := rfl

private theorem targetBody_layout :
    slice targetBody 413 17 ++ (slice targetBody 430 17 ++ (slice targetBody 447 17 ++ (slice targetBody 464 17 ++ (slice targetBody 481 1)))) = slice targetBody 413 69 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 357 69) (slice targetBody 413 69) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 binding4))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 357 69) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M)))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 357 69) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 413 69) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.SeparatedAttentionSource.Second
