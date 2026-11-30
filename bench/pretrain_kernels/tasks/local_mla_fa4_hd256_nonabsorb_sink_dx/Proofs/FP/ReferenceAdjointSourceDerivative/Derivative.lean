import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceAdjointSourceDerivative.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceAdjointSourceDerivative.Derivative

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceAdjointSourceDerivative

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 307 17) (slice targetBody 307 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 307 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 324 17) (slice targetBody 324 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 324 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 341 17) (slice targetBody 341 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 341 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 358 17) (slice targetBody 358 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 358 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 375 8) (slice targetBody 375 8) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 375 8) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 307 17 ++ (slice donorBody 324 17 ++ (slice donorBody 341 17 ++ (slice donorBody 358 17 ++ (slice donorBody 375 8)))) = slice donorBody 307 76 := rfl

private theorem targetBody_layout :
    slice targetBody 307 17 ++ (slice targetBody 324 17 ++ (slice targetBody 341 17 ++ (slice targetBody 358 17 ++ (slice targetBody 375 8)))) = slice targetBody 307 76 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 307 76) (slice targetBody 307 76) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 binding4))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 307 76) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M)))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 307 76) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 307 76) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceAdjointSourceDerivative.Derivative
