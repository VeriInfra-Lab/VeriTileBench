import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateRotaryAdjointSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateRotaryAdjointSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part3

private theorem binding0 : ProgramCorrespondence names (slice donor 1030 15) (slice target 824 15) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 1030 15) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 1045 15) (slice target 839 15) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 1045 15) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 1060 5) (slice target 854 5) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 1060 5) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 1030 15 ++ (slice donor 1045 15 ++ (slice donor 1060 5)) = slice donor 1030 35 := rfl

private theorem target_layout : slice target 824 15 ++ (slice target 839 15 ++ (slice target 854 5)) = slice target 824 35 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 1030 35) (slice target 824 35) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (binding2))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 1030 35) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (bounds2 M))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 1030 35) (relabel names.symm s) t) :
    Trace M limits (slice target 824 35) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part3
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateRotaryAdjointSource
