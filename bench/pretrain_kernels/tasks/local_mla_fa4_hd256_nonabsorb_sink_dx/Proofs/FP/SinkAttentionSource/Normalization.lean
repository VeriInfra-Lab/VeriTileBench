import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.SinkAttentionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.SinkAttentionSource.Normalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.SinkAttentionSource

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 320 17) (slice targetBody 320 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 320 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 337 17) (slice targetBody 337 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 337 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 354 17) (slice targetBody 354 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 354 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 371 17) (slice targetBody 371 17) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 371 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 388 17) (slice targetBody 388 17) := by
  prove_gradient_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 388 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 405 11) (slice targetBody 405 11) := by
  prove_gradient_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 405 11) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 320 17 ++ (slice donorBody 337 17 ++ (slice donorBody 354 17 ++ (slice donorBody 371 17 ++ (slice donorBody 388 17 ++ (slice donorBody 405 11))))) = slice donorBody 320 96 := rfl

private theorem targetBody_layout :
    slice targetBody 320 17 ++ (slice targetBody 337 17 ++ (slice targetBody 354 17 ++ (slice targetBody 371 17 ++ (slice targetBody 388 17 ++ (slice targetBody 405 11))))) = slice targetBody 320 96 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 320 96) (slice targetBody 320 96) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 320 96) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 320 96) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 320 96) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.SinkAttentionSource.Normalization
