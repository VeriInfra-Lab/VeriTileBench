import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.ReferenceTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part8

private theorem binding0 : ProgramCorrespondence names (slice donor 566 15) (slice target 579 15) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 566 15) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 581 15) (slice target 594 15) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 581 15) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 596 15) (slice target 609 15) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 596 15) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 611 15) (slice target 624 15) := by
  prove_signed_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 611 15) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 626 15) (slice target 639 15) := by
  prove_signed_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 626 15) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 641 15) (slice target 654 15) := by
  prove_signed_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 641 15) := by
  prove_bound_transfer capacity

private theorem binding6 : ProgramCorrespondence names (slice donor 656 2) (slice target 669 2) := by
  prove_signed_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 656 2) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 566 15 ++ (slice donor 581 15 ++ (slice donor 596 15 ++ (slice donor 611 15 ++ (slice donor 626 15 ++ (slice donor 641 15 ++ (slice donor 656 2)))))) = slice donor 566 92 := rfl

private theorem target_layout : slice target 579 15 ++ (slice target 594 15 ++ (slice target 609 15 ++ (slice target 624 15 ++ (slice target 639 15 ++ (slice target 654 15 ++ (slice target 669 2)))))) = slice target 579 92 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 566 92) (slice target 579 92) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (binding6))))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 566 92) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (bounds6 M))))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 566 92) (relabel names.symm s) t) :
    Trace M limits (slice target 579 92) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part8
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceTailSource
