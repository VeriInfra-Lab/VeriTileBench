import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part1

private theorem binding0 : ProgramCorrespondence names (slice donor 264 12) (slice target 264 12) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 264 12) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 276 8) (slice target 276 8) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 276 8) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 264 12 ++ (slice donor 276 8) = slice donor 264 20 := rfl

private theorem target_layout : slice target 264 12 ++ (slice target 276 8) = slice target 264 20 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 264 20) (slice target 264 20) :=
  donor_layout ▸ target_layout ▸ join binding0 (binding1)

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 264 20) :=
  donor_layout ▸ append (bounds0 M) (bounds1 M)

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 264 20) (relabel names.symm s) t) :
    Trace M limits (slice target 264 20) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part1
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceAttentionSource
