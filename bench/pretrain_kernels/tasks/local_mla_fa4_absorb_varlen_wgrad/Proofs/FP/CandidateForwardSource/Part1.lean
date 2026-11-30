import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part1

private theorem binding0 : ProgramCorrespondence names (slice donor 320 24) (slice target 320 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 320 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 344 2) (slice target 344 2) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 344 2) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 320 24 ++ (slice donor 344 2) = slice donor 320 26 := rfl

private theorem target_layout : slice target 320 24 ++ (slice target 344 2) = slice target 320 26 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 320 26) (slice target 320 26) :=
  donor_layout ▸ target_layout ▸ join binding0 (binding1)

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 320 26) :=
  donor_layout ▸ append (bounds0 M) (bounds1 M)

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 320 26) (relabel names.symm s) t) :
    Trace M limits (slice target 320 26) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part1
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateForwardSource
