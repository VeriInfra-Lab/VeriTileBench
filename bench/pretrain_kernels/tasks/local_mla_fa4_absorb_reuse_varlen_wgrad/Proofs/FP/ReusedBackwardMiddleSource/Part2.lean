import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedBackwardMiddleSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardMiddleSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part2

private theorem binding0 : ProgramCorrespondence names (slice donor 869 23) (slice target 841 23) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 869 23) := by
  prove_bound_transfer capacity

theorem correspondence : ProgramCorrespondence names (slice donor 869 23) (slice target 841 23) :=
  binding0

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 869 23) :=
  bounds0 M

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 869 23) (relabel names.symm s) t) :
    Trace M limits (slice target 841 23) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part2
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardMiddleSource
