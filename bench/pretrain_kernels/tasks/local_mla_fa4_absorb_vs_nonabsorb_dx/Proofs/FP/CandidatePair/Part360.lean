import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair.Part360

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 360 12) (slice targetBody 360 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 360 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 372 12) (slice targetBody 372 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 372 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 384 12) (slice targetBody 384 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 384 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 396 12) (slice targetBody 396 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 396 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 408 12) (slice targetBody 408 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 408 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 420 12) (slice targetBody 420 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 420 12) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 360 12 ++ (slice donorBody 372 12 ++ (slice donorBody 384 12 ++ (slice donorBody 396 12 ++ (slice donorBody 408 12 ++ (slice donorBody 420 12))))) = slice donorBody 360 72 := rfl

private theorem targetBody_layout :
    slice targetBody 360 12 ++ (slice targetBody 372 12 ++ (slice targetBody 384 12 ++ (slice targetBody 396 12 ++ (slice targetBody 408 12 ++ (slice targetBody 420 12))))) = slice targetBody 360 72 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 360 72) (slice targetBody 360 72) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 binding5)))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 360 72) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 360 72) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 360 72) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.CandidatePair.Part360
