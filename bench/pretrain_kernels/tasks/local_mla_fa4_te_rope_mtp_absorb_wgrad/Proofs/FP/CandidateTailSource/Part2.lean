import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

namespace Part2

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 437 24) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 461 24) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 485 24) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 509 24) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 533 4) := by
  prove_bound_transfer capacity

private theorem donor_layout : slice donor 437 24 ++ (slice donor 461 24 ++ (slice donor 485 24 ++ (slice donor 509 24 ++ (slice donor 533 4)))) = slice donor 437 100 := rfl

theorem bounded (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 437 100) :=
  donor_layout ▸ append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M))))

#axiomsClean bounded

end Part2
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateTailSource
