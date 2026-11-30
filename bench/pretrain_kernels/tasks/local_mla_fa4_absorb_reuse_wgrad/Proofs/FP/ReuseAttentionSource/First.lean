import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.ReuseAttentionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.ReuseAttentionSource.First

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.ReuseAttentionSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 260 17) (slice targetBody 260 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 260 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 277 17) (slice targetBody 277 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 277 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 294 17) (slice targetBody 294 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 294 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 311 17) (slice targetBody 311 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 311 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 328 17) (slice targetBody 328 17) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 328 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 345 9) (slice targetBody 345 9) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 345 9) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 260 17 ++ (slice donorBody 277 17 ++ (slice donorBody 294 17 ++ (slice donorBody 311 17 ++ (slice donorBody 328 17 ++ (slice donorBody 345 9))))) = slice donorBody 260 94 := rfl

private theorem targetBody_layout :
    slice targetBody 260 17 ++ (slice targetBody 277 17 ++ (slice targetBody 294 17 ++ (slice targetBody 311 17 ++ (slice targetBody 328 17 ++ (slice targetBody 345 9))))) = slice targetBody 260 94 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 260 94) (slice targetBody 260 94) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 260 94) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 260 94) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 260 94) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.ReuseAttentionSource.First
