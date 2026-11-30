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

namespace Part7

private theorem binding0 : ProgramCorrespondence names (slice donor 456 15) (slice target 469 15) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 456 15) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 471 15) (slice target 484 15) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 471 15) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 486 15) (slice target 499 15) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 486 15) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 501 15) (slice target 514 15) := by
  prove_signed_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 501 15) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 516 15) (slice target 529 15) := by
  prove_signed_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 516 15) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 531 15) (slice target 544 15) := by
  prove_signed_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 531 15) := by
  prove_bound_transfer capacity

private theorem binding6 : ProgramCorrespondence names (slice donor 546 15) (slice target 559 15) := by
  prove_signed_position_correspondence

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 546 15) := by
  prove_bound_transfer capacity

private theorem binding7 : ProgramCorrespondence names (slice donor 561 5) (slice target 574 5) := by
  prove_signed_position_correspondence

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 561 5) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 456 15 ++ (slice donor 471 15 ++ (slice donor 486 15 ++ (slice donor 501 15 ++ (slice donor 516 15 ++ (slice donor 531 15 ++ (slice donor 546 15 ++ (slice donor 561 5))))))) = slice donor 456 110 := rfl

private theorem target_layout : slice target 469 15 ++ (slice target 484 15 ++ (slice target 499 15 ++ (slice target 514 15 ++ (slice target 529 15 ++ (slice target 544 15 ++ (slice target 559 15 ++ (slice target 574 5))))))) = slice target 469 110 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 456 110) (slice target 469 110) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (binding7)))))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 456 110) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (bounds7 M)))))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 456 110) (relabel names.symm s) t) :
    Trace M limits (slice target 469 110) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part7
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.ReferenceTailSource
