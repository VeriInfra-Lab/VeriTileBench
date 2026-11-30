import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.PackedAdjointSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PackedAdjointSource.Key

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PackedAdjointSource

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 826 17) (slice targetBody 888 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 826 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 843 17) (slice targetBody 905 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 843 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 860 17) (slice targetBody 922 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 860 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 877 17) (slice targetBody 939 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 877 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 894 16) (slice targetBody 956 16) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 894 16) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 826 17 ++ (slice donorBody 843 17 ++ (slice donorBody 860 17 ++ (slice donorBody 877 17 ++ (slice donorBody 894 16)))) = slice donorBody 826 84 := rfl

private theorem targetBody_layout :
    slice targetBody 888 17 ++ (slice targetBody 905 17 ++ (slice targetBody 922 17 ++ (slice targetBody 939 17 ++ (slice targetBody 956 16)))) = slice targetBody 888 84 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 826 84) (slice targetBody 888 84) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 binding4))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 826 84) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M)))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 826 84) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 888 84) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PackedAdjointSource.Key
