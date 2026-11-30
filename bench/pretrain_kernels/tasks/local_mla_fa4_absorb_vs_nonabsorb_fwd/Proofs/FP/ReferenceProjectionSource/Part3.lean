import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part3

private theorem binding0 : ProgramCorrespondence names (slice donor 154 15) (slice target 145 15) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 154 15) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 169 15) (slice target 160 15) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 169 15) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 184 11) (slice target 175 11) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 184 11) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 154 15 ++ (slice donor 169 15 ++ (slice donor 184 11)) = slice donor 154 41 := rfl

private theorem target_layout : slice target 145 15 ++ (slice target 160 15 ++ (slice target 175 11)) = slice target 145 41 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 154 41) (slice target 145 41) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (binding2))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 154 41) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (bounds2 M))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 154 41) (relabel names.symm s) t) :
    Trace M limits (slice target 145 41) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part3
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceProjectionSource
