import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceProjectionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part1

private theorem binding0 : ProgramCorrespondence names (slice donor 0 15) (slice target 0 15) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 0 15) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 15 15) (slice target 15 15) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 15 15) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 30 15) (slice target 30 15) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 30 15) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 45 15) (slice target 45 15) := by
  prove_signed_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 45 15) := by
  prove_bound_transfer capacity

private theorem binding4 : ProgramCorrespondence names (slice donor 60 10) (slice target 60 10) := by
  prove_signed_position_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 60 10) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 0 15 ++ (slice donor 15 15 ++ (slice donor 30 15 ++ (slice donor 45 15 ++ (slice donor 60 10)))) = slice donor 0 70 := rfl

private theorem target_layout : slice target 0 15 ++ (slice target 15 15 ++ (slice target 30 15 ++ (slice target 45 15 ++ (slice target 60 10)))) = slice target 0 70 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 0 70) (slice target 0 70) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (join binding3 (binding4))))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 70) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M))))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 70) (relabel names.symm s) t) :
    Trace M limits (slice target 0 70) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part1
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceProjectionSource
