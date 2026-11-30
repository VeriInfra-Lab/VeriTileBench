import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateSinkLate.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkLate.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkLate

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 320 12) (slice targetBody 320 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 320 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 332 12) (slice targetBody 332 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 332 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 344 12) (slice targetBody 344 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 344 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 356 12) (slice targetBody 356 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 356 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 368 12) (slice targetBody 368 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 368 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 380 12) (slice targetBody 380 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 380 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 392 12) (slice targetBody 392 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 392 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 404 12) (slice targetBody 404 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 404 12) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 416 12) (slice targetBody 416 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 416 12) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 428 12) (slice targetBody 428 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 428 12) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 440 12) (slice targetBody 440 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 440 12) := by
  prove_bound_transfer capacity

private theorem binding11 :
    ProgramCorrespondence names (slice donorBody 452 6) (slice targetBody 452 6) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 452 6) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 320 12 ++ (slice donorBody 332 12 ++ (slice donorBody 344 12 ++ (slice donorBody 356 12 ++ (slice donorBody 368 12 ++ (slice donorBody 380 12 ++ (slice donorBody 392 12 ++ (slice donorBody 404 12 ++ (slice donorBody 416 12 ++ (slice donorBody 428 12 ++ (slice donorBody 440 12 ++ (slice donorBody 452 6))))))))))) = slice donorBody 320 138 := rfl

private theorem targetBody_layout :
    slice targetBody 320 12 ++ (slice targetBody 332 12 ++ (slice targetBody 344 12 ++ (slice targetBody 356 12 ++ (slice targetBody 368 12 ++ (slice targetBody 380 12 ++ (slice targetBody 392 12 ++ (slice targetBody 404 12 ++ (slice targetBody 416 12 ++ (slice targetBody 428 12 ++ (slice targetBody 440 12 ++ (slice targetBody 452 6))))))))))) = slice targetBody 320 138 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 320 138) (slice targetBody 320 138) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 binding11)))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 320 138) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (bounds11 M))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 320 138) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 320 138) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateSinkLate.Block
