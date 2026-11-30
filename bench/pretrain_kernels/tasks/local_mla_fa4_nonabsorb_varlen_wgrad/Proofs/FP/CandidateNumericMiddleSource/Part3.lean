import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateNumericMiddleSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericMiddleSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part3

private theorem binding0 : ProgramCorrespondence names (slice donor 449 14) (slice target 426 14) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 449 14) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 463 2) (slice target 440 2) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 463 2) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 449 14 ++ (slice donor 463 2) = slice donor 449 16 := rfl

private theorem target_layout : slice target 426 14 ++ (slice target 440 2) = slice target 426 16 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 449 16) (slice target 426 16) :=
  donor_layout ▸ target_layout ▸ join binding0 (binding1)

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 449 16) :=
  donor_layout ▸ append (bounds0 M) (bounds1 M)

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 449 16) (relabel names.symm s) t) :
    Trace M limits (slice target 426 16) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part3
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateNumericMiddleSource
