import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceTailSource.InputGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceTailSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 552 12) (slice targetBody 503 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 552 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 564 12) (slice targetBody 515 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 564 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 576 12) (slice targetBody 527 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 576 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 588 12) (slice targetBody 539 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 588 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 600 12) (slice targetBody 551 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 600 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 612 12) (slice targetBody 563 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 612 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 624 12) (slice targetBody 575 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 624 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 636 12) (slice targetBody 587 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 636 12) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 648 12) (slice targetBody 599 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 648 12) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 660 12) (slice targetBody 611 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 660 12) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 672 12) (slice targetBody 623 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 672 12) := by
  prove_bound_transfer capacity

private theorem binding11 :
    ProgramCorrespondence names (slice donorBody 684 12) (slice targetBody 635 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 684 12) := by
  prove_bound_transfer capacity

private theorem binding12 :
    ProgramCorrespondence names (slice donorBody 696 12) (slice targetBody 647 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 696 12) := by
  prove_bound_transfer capacity

private theorem binding13 :
    ProgramCorrespondence names (slice donorBody 708 12) (slice targetBody 659 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 708 12) := by
  prove_bound_transfer capacity

private theorem binding14 :
    ProgramCorrespondence names (slice donorBody 720 12) (slice targetBody 671 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 720 12) := by
  prove_bound_transfer capacity

private theorem binding15 :
    ProgramCorrespondence names (slice donorBody 732 8) (slice targetBody 683 8) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 732 8) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 552 12 ++ (slice donorBody 564 12 ++ (slice donorBody 576 12 ++ (slice donorBody 588 12 ++ (slice donorBody 600 12 ++ (slice donorBody 612 12 ++ (slice donorBody 624 12 ++ (slice donorBody 636 12 ++ (slice donorBody 648 12 ++ (slice donorBody 660 12 ++ (slice donorBody 672 12 ++ (slice donorBody 684 12 ++ (slice donorBody 696 12 ++ (slice donorBody 708 12 ++ (slice donorBody 720 12 ++ (slice donorBody 732 8))))))))))))))) = slice donorBody 552 188 := rfl

private theorem targetBody_layout :
    slice targetBody 503 12 ++ (slice targetBody 515 12 ++ (slice targetBody 527 12 ++ (slice targetBody 539 12 ++ (slice targetBody 551 12 ++ (slice targetBody 563 12 ++ (slice targetBody 575 12 ++ (slice targetBody 587 12 ++ (slice targetBody 599 12 ++ (slice targetBody 611 12 ++ (slice targetBody 623 12 ++ (slice targetBody 635 12 ++ (slice targetBody 647 12 ++ (slice targetBody 659 12 ++ (slice targetBody 671 12 ++ (slice targetBody 683 8))))))))))))))) = slice targetBody 503 188 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 552 188) (slice targetBody 503 188) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 binding15)))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 552 188) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (bounds15 M))))))))))))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 552 188) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 503 188) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceTailSource.InputGradient
