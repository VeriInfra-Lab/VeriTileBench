import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dx.Proofs.FP.ReferenceMiddleSourceRotaryJoin.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceMiddleSourceRotaryJoin.RotaryJoin

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceMiddleSourceRotaryJoin

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 363 17) (slice targetBody 383 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 363 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 380 17) (slice targetBody 400 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 380 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 397 17) (slice targetBody 417 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 397 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 414 17) (slice targetBody 434 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 414 17) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 431 17) (slice targetBody 451 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 431 17) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 448 17) (slice targetBody 468 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 448 17) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 465 17) (slice targetBody 485 17) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 465 17) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 482 1) (slice targetBody 502 1) := by
  first | prove_gradient_correspondence | prove_reduction_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 482 1) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 363 17 ++ (slice donorBody 380 17 ++ (slice donorBody 397 17 ++ (slice donorBody 414 17 ++ (slice donorBody 431 17 ++ (slice donorBody 448 17 ++ (slice donorBody 465 17 ++ (slice donorBody 482 1))))))) = slice donorBody 363 120 := rfl

private theorem targetBody_layout :
    slice targetBody 383 17 ++ (slice targetBody 400 17 ++ (slice targetBody 417 17 ++ (slice targetBody 434 17 ++ (slice targetBody 451 17 ++ (slice targetBody 468 17 ++ (slice targetBody 485 17 ++ (slice targetBody 502 1))))))) = slice targetBody 383 120 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 363 120) (slice targetBody 383 120) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 binding7)))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 363 120) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (bounds7 M))))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 363 120) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 383 120) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dx.ReferenceMiddleSourceRotaryJoin.RotaryJoin
