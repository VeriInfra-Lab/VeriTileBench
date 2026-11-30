import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateAdjointSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part7

private theorem binding0 : ProgramCorrespondence names (slice donor 803 24) (slice target 794 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 803 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 827 24) (slice target 818 24) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 827 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 851 24) (slice target 842 24) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 851 24) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 875 24) (slice target 866 24) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 875 24) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 899 24) (slice target 890 24) := by
  prove_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 899 24) := by
  prove_bound_transfer capacity

private theorem binding5 : ProgramCorrespondence names (slice donor 923 3) (slice target 914 3) := by
  prove_position_correspondence

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 923 3) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 803 24 ++ (slice donor 827 24 ++ (slice donor 851 24 ++ (slice donor 875 24 ++ (slice donor 899 24 ++ (slice donor 923 3))))) = slice donor 803 123 := rfl

private theorem target_layout : slice target 794 24 ++ (slice target 818 24 ++ (slice target 842 24 ++ (slice target 866 24 ++ (slice target 890 24 ++ (slice target 914 3))))) = slice target 794 123 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 803 123) (slice target 794 123) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (binding5)))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 803 123) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (bounds5 M)))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 803 123) (relabel names.symm s) t) :
    Trace M limits (slice target 794 123) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part7
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateAdjointSource
