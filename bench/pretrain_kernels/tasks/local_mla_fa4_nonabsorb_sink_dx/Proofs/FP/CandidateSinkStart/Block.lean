import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkStart.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkStart.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkStart

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 0 12) (slice targetBody 0 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 12 12) (slice targetBody 12 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 12 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 24 12) (slice targetBody 24 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 24 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 36 12) (slice targetBody 36 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 36 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 48 12) (slice targetBody 48 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 48 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 60 12) (slice targetBody 60 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 60 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 72 12) (slice targetBody 72 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 72 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 84 6) (slice targetBody 84 6) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 84 6) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 0 12 ++ (slice donorBody 12 12 ++ (slice donorBody 24 12 ++ (slice donorBody 36 12 ++ (slice donorBody 48 12 ++ (slice donorBody 60 12 ++ (slice donorBody 72 12 ++ (slice donorBody 84 6))))))) = slice donorBody 0 90 := rfl

private theorem targetBody_layout :
    slice targetBody 0 12 ++ (slice targetBody 12 12 ++ (slice targetBody 24 12 ++ (slice targetBody 36 12 ++ (slice targetBody 48 12 ++ (slice targetBody 60 12 ++ (slice targetBody 72 12 ++ (slice targetBody 84 6))))))) = slice targetBody 0 90 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 0 90) (slice targetBody 0 90) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 binding7)))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 90) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (bounds7 M))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 0 90) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 0 90) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkStart.Block
