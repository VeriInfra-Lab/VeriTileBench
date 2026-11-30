import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateForwardSource.Rotation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateForwardSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem bounds0 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 186 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 203 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 220 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 237 17) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 254 2) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 186 17 ++ (slice donorBody 203 17 ++ (slice donorBody 220 17 ++ (slice donorBody 237 17 ++ (slice donorBody 254 2)))) = slice donorBody 186 70 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donorBody 186 70) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M)))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateForwardSource.Rotation
