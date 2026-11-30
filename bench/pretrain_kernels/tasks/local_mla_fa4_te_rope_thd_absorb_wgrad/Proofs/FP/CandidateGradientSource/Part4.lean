import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part4

private theorem binding0 : ProgramCorrespondence names (slice donor 666 24) (slice target 657 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 666 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 690 24) (slice target 681 24) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 690 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 714 24) (slice target 705 24) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 714 24) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 738 24) (slice target 729 24) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 738 24) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 762 13) (slice target 753 13) := by
  prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 762 13) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 666 24 ++ (slice donor 690 24 ++ (slice donor 714 24 ++ (slice donor 738 24 ++ (slice donor 762 13)))) = slice donor 666 109 := rfl

private theorem target_layout : slice target 657 24 ++ (slice target 681 24 ++ (slice target 705 24 ++ (slice target 729 24 ++ (slice target 753 13)))) = slice target 657 109 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 666 109) (slice target 657 109) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (binding4))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 666 109) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 666 109) (relabel names.symm s) t) :
    Trace M limits (slice target 657 109) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part4
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateGradientSource
