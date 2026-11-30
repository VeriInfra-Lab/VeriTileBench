import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateRemainderSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateRemainderSource.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateRemainderSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 477 12) (slice targetBody 517 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 477 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 489 12) (slice targetBody 529 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 489 12) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 501 12) (slice targetBody 541 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 501 12) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 513 12) (slice targetBody 553 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 513 12) := by
  prove_bound_transfer capacity

private theorem binding4 :
    ProgramCorrespondence names (slice donorBody 525 12) (slice targetBody 565 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 525 12) := by
  prove_bound_transfer capacity

private theorem binding5 :
    ProgramCorrespondence names (slice donorBody 537 12) (slice targetBody 577 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 537 12) := by
  prove_bound_transfer capacity

private theorem binding6 :
    ProgramCorrespondence names (slice donorBody 549 12) (slice targetBody 589 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 549 12) := by
  prove_bound_transfer capacity

private theorem binding7 :
    ProgramCorrespondence names (slice donorBody 561 12) (slice targetBody 601 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 561 12) := by
  prove_bound_transfer capacity

private theorem binding8 :
    ProgramCorrespondence names (slice donorBody 573 12) (slice targetBody 613 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 573 12) := by
  prove_bound_transfer capacity

private theorem binding9 :
    ProgramCorrespondence names (slice donorBody 585 12) (slice targetBody 625 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 585 12) := by
  prove_bound_transfer capacity

private theorem binding10 :
    ProgramCorrespondence names (slice donorBody 597 12) (slice targetBody 637 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 597 12) := by
  prove_bound_transfer capacity

private theorem binding11 :
    ProgramCorrespondence names (slice donorBody 609 12) (slice targetBody 649 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 609 12) := by
  prove_bound_transfer capacity

private theorem binding12 :
    ProgramCorrespondence names (slice donorBody 621 12) (slice targetBody 661 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds12 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 621 12) := by
  prove_bound_transfer capacity

private theorem binding13 :
    ProgramCorrespondence names (slice donorBody 633 12) (slice targetBody 673 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds13 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 633 12) := by
  prove_bound_transfer capacity

private theorem binding14 :
    ProgramCorrespondence names (slice donorBody 645 12) (slice targetBody 685 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds14 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 645 12) := by
  prove_bound_transfer capacity

private theorem binding15 :
    ProgramCorrespondence names (slice donorBody 657 12) (slice targetBody 697 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds15 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 657 12) := by
  prove_bound_transfer capacity

private theorem binding16 :
    ProgramCorrespondence names (slice donorBody 669 12) (slice targetBody 709 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds16 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 669 12) := by
  prove_bound_transfer capacity

private theorem binding17 :
    ProgramCorrespondence names (slice donorBody 681 12) (slice targetBody 721 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds17 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 681 12) := by
  prove_bound_transfer capacity

private theorem binding18 :
    ProgramCorrespondence names (slice donorBody 693 12) (slice targetBody 733 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds18 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 693 12) := by
  prove_bound_transfer capacity

private theorem binding19 :
    ProgramCorrespondence names (slice donorBody 705 12) (slice targetBody 745 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds19 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 705 12) := by
  prove_bound_transfer capacity

private theorem binding20 :
    ProgramCorrespondence names (slice donorBody 717 12) (slice targetBody 757 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds20 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 717 12) := by
  prove_bound_transfer capacity

private theorem binding21 :
    ProgramCorrespondence names (slice donorBody 729 12) (slice targetBody 769 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds21 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 729 12) := by
  prove_bound_transfer capacity

private theorem binding22 :
    ProgramCorrespondence names (slice donorBody 741 12) (slice targetBody 781 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds22 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 741 12) := by
  prove_bound_transfer capacity

private theorem binding23 :
    ProgramCorrespondence names (slice donorBody 753 12) (slice targetBody 793 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds23 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 753 12) := by
  prove_bound_transfer capacity

private theorem binding24 :
    ProgramCorrespondence names (slice donorBody 765 12) (slice targetBody 805 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds24 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 765 12) := by
  prove_bound_transfer capacity

private theorem binding25 :
    ProgramCorrespondence names (slice donorBody 777 12) (slice targetBody 817 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds25 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 777 12) := by
  prove_bound_transfer capacity

private theorem binding26 :
    ProgramCorrespondence names (slice donorBody 789 12) (slice targetBody 829 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds26 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 789 12) := by
  prove_bound_transfer capacity

private theorem binding27 :
    ProgramCorrespondence names (slice donorBody 801 12) (slice targetBody 841 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds27 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 801 12) := by
  prove_bound_transfer capacity

private theorem binding28 :
    ProgramCorrespondence names (slice donorBody 813 12) (slice targetBody 853 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds28 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 813 12) := by
  prove_bound_transfer capacity

private theorem binding29 :
    ProgramCorrespondence names (slice donorBody 825 12) (slice targetBody 865 12) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds29 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 825 12) := by
  prove_bound_transfer capacity

private theorem binding30 :
    ProgramCorrespondence names (slice donorBody 837 5) (slice targetBody 877 5) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds30 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 837 5) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 477 12 ++ (slice donorBody 489 12 ++ (slice donorBody 501 12 ++ (slice donorBody 513 12 ++ (slice donorBody 525 12 ++ (slice donorBody 537 12 ++ (slice donorBody 549 12 ++ (slice donorBody 561 12 ++ (slice donorBody 573 12 ++ (slice donorBody 585 12 ++ (slice donorBody 597 12 ++ (slice donorBody 609 12 ++ (slice donorBody 621 12 ++ (slice donorBody 633 12 ++ (slice donorBody 645 12 ++ (slice donorBody 657 12 ++ (slice donorBody 669 12 ++ (slice donorBody 681 12 ++ (slice donorBody 693 12 ++ (slice donorBody 705 12 ++ (slice donorBody 717 12 ++ (slice donorBody 729 12 ++ (slice donorBody 741 12 ++ (slice donorBody 753 12 ++ (slice donorBody 765 12 ++ (slice donorBody 777 12 ++ (slice donorBody 789 12 ++ (slice donorBody 801 12 ++ (slice donorBody 813 12 ++ (slice donorBody 825 12 ++ (slice donorBody 837 5)))))))))))))))))))))))))))))) = slice donorBody 477 365 := rfl

private theorem targetBody_layout :
    slice targetBody 517 12 ++ (slice targetBody 529 12 ++ (slice targetBody 541 12 ++ (slice targetBody 553 12 ++ (slice targetBody 565 12 ++ (slice targetBody 577 12 ++ (slice targetBody 589 12 ++ (slice targetBody 601 12 ++ (slice targetBody 613 12 ++ (slice targetBody 625 12 ++ (slice targetBody 637 12 ++ (slice targetBody 649 12 ++ (slice targetBody 661 12 ++ (slice targetBody 673 12 ++ (slice targetBody 685 12 ++ (slice targetBody 697 12 ++ (slice targetBody 709 12 ++ (slice targetBody 721 12 ++ (slice targetBody 733 12 ++ (slice targetBody 745 12 ++ (slice targetBody 757 12 ++ (slice targetBody 769 12 ++ (slice targetBody 781 12 ++ (slice targetBody 793 12 ++ (slice targetBody 805 12 ++ (slice targetBody 817 12 ++ (slice targetBody 829 12 ++ (slice targetBody 841 12 ++ (slice targetBody 853 12 ++ (slice targetBody 865 12 ++ (slice targetBody 877 5)))))))))))))))))))))))))))))) = slice targetBody 517 365 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 477 365) (slice targetBody 517 365) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 (join binding12 (join binding13 (join binding14 (join binding15 (join binding16 (join binding17 (join binding18 (join binding19 (join binding20 (join binding21 (join binding22 (join binding23 (join binding24 (join binding25 (join binding26 (join binding27 (join binding28 (join binding29 binding30))))))))))))))))))))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 477 365) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (append (bounds12 M) (append (bounds13 M) (append (bounds14 M) (append (bounds15 M) (append (bounds16 M) (append (bounds17 M) (append (bounds18 M) (append (bounds19 M) (append (bounds20 M) (append (bounds21 M) (append (bounds22 M) (append (bounds23 M) (append (bounds24 M) (append (bounds25 M) (append (bounds26 M) (append (bounds27 M) (append (bounds28 M) (append (bounds29 M) (bounds30 M)))))))))))))))))))))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 477 365) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 517 365) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateRemainderSource.Block
