import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparedSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparedSource.Stage03

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparedSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 192 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 209 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 226 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 243 13) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 192 17 ++ (slice donorBody 209 17 ++ (slice donorBody 226 17 ++ (slice donorBody 243 13))) = slice donorBody 192 64 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 192 64) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (bounds3 M))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidatePreparedSource.Stage03
