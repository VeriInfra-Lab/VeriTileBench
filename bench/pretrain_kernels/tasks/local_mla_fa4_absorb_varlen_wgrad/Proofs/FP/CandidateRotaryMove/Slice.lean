import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateRotaryMove.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateRotaryMove

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Slice

private theorem binding0 : ProgramCorrespondence names (slice donor 80 24) (slice target 75 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 80 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 104 24) (slice target 99 24) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 104 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 128 16) (slice target 123 16) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 128 16) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 80 24 ++ (slice donor 104 24 ++ (slice donor 128 16)) = slice donor 80 64 := rfl

private theorem target_layout : slice target 75 24 ++ (slice target 99 24 ++ (slice target 123 16)) = slice target 75 64 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 80 64) (slice target 75 64) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (binding2))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 80 64) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (bounds2 M))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 80 64) (relabel names.symm s) t) :
    Trace M limits (slice target 75 64) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Slice
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateRotaryMove
