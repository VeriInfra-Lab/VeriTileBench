import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateBackwardMiddleSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardMiddleSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part1

private theorem binding0 : ProgramCorrespondence names (slice donor 680 24) (slice target 666 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 680 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 704 24) (slice target 690 24) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 704 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 728 24) (slice target 714 24) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 728 24) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 752 14) (slice target 738 14) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 752 14) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 680 24 ++ (slice donor 704 24 ++ (slice donor 728 24 ++ (slice donor 752 14))) = slice donor 680 86 := rfl

private theorem target_layout : slice target 666 24 ++ (slice target 690 24 ++ (slice target 714 24 ++ (slice target 738 14))) = slice target 666 86 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 680 86) (slice target 666 86) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (binding3)))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 680 86) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (bounds3 M)))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 680 86) (relabel names.symm s) t) :
    Trace M limits (slice target 666 86) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part1
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateBackwardMiddleSource
