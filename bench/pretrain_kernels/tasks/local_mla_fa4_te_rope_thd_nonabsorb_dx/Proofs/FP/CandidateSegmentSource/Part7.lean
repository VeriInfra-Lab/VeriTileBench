import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateSegmentSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part7

private theorem binding0 : ProgramCorrespondence names (slice donor 649 15) (slice target 640 15) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 649 15) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 664 15) (slice target 655 15) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 664 15) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 679 15) (slice target 670 15) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 679 15) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 694 15) (slice target 685 15) := by
  prove_signed_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 694 15) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 709 15) (slice target 700 15) := by
  prove_signed_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 709 15) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 724 6) (slice target 715 6) := by
  prove_signed_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 724 6) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 649 15 ++ (slice donor 664 15 ++ (slice donor 679 15 ++ (slice donor 694 15 ++ (slice donor 709 15 ++ (slice donor 724 6))))) = slice donor 649 81 := rfl

private theorem target_layout : slice target 640 15 ++ (slice target 655 15 ++ (slice target 670 15 ++ (slice target 685 15 ++ (slice target 700 15 ++ (slice target 715 6))))) = slice target 640 81 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 649 81) (slice target 640 81) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (binding5)))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 649 81) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M)))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 649 81) (relabel names.symm s) t) :
    Trace M limits (slice target 640 81) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part7
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateSegmentSource
