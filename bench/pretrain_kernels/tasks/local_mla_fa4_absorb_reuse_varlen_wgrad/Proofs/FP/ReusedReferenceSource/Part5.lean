import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedReferenceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part5

private theorem binding0 : ProgramCorrespondence names (slice donor 380 24) (slice target 380 24) := by
  prove_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 380 24) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 404 24) (slice target 404 24) := by
  prove_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 404 24) := by
  prove_bound_transfer capacity

private theorem binding2 : ProgramCorrespondence names (slice donor 428 24) (slice target 428 24) := by
  prove_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 428 24) := by
  prove_bound_transfer capacity

private theorem binding3 : ProgramCorrespondence names (slice donor 452 21) (slice target 452 21) := by
  prove_position_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 452 21) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 380 24 ++ (slice donor 404 24 ++ (slice donor 428 24 ++ (slice donor 452 21))) = slice donor 380 93 := rfl

private theorem target_layout : slice target 380 24 ++ (slice target 404 24 ++ (slice target 428 24 ++ (slice target 452 21))) = slice target 380 93 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 380 93) (slice target 380 93) :=
  donor_layout ▸ target_layout ▸ join binding0 (join binding1 (join binding2 (binding3)))

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 380 93) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (bounds3 M)))

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 380 93) (relabel names.symm s) t) :
    Trace M limits (slice target 380 93) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part5
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedReferenceSource
