import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_dx.Proofs.FP.ReferencePrefixSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_dx.ReferencePrefixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part6

private theorem binding0 : ProgramCorrespondence names (slice donor 309 24) (slice target 309 24) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 309 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 333 24) (slice target 333 24) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 333 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 357 24) (slice target 357 24) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 357 24) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 381 24) (slice target 381 24) := by
  prove_signed_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 381 24) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 405 19) (slice target 405 19) := by
  prove_signed_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 405 19) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 309 24 ++ (slice donor 333 24 ++ (slice donor 357 24 ++ (slice donor 381 24 ++ (slice donor 405 19)))) = slice donor 309 115 := rfl

private theorem target_layout : slice target 309 24 ++ (slice target 333 24 ++ (slice target 357 24 ++ (slice target 381 24 ++ (slice target 405 19)))) = slice target 309 115 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 309 115) (slice target 309 115) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (binding4))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 309 115) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 309 115) (relabel names.symm s) t) :
    Trace M limits (slice target 309 115) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part6
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_dx.ReferencePrefixSource
