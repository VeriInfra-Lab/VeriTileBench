import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceGradientSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceGradientSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part2

private theorem binding0 : ProgramCorrespondence names (slice donor 318 12) (slice target 387 12) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 318 12) := by
  prove_bound_transfer capacity

private theorem binding1 : ProgramCorrespondence names (slice donor 330 9) (slice target 399 9) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 330 9) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 318 12 ++ (slice donor 330 9) = slice donor 318 21 := rfl

private theorem target_layout : slice target 387 12 ++ (slice target 399 9) = slice target 387 21 := rfl

theorem correspondence : ProgramCorrespondence names (slice donor 318 21) (slice target 387 21) :=
  donor_layout ▸ target_layout ▸ join binding0 (binding1)

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 318 21) :=
  donor_layout ▸ append (bounds0 M) (bounds1 M)

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 318 21) (relabel names.symm s) t) :
    Trace M limits (slice target 387 21) s (relabel names t) :=
  correspondence.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ (bounded M) _ ran.safe)

#axiomsClean correspondence
#axiomsClean bounded
#axiomsClean execute

end Part2
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceGradientSource
