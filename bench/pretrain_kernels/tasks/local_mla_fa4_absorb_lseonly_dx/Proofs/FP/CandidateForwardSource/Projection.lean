import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.CandidateForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateForwardSource.Projection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateForwardSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem bounds0 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 80 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 97 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 114 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 131 17) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 148 17) := by
  prove_bound_transfer capacity

private theorem bounds5 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 165 17) := by
  prove_bound_transfer capacity

private theorem bounds6 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 182 4) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 80 17 ++ (slice donorBody 97 17 ++ (slice donorBody 114 17 ++ (slice donorBody 131 17 ++ (slice donorBody 148 17 ++ (slice donorBody 165 17 ++ (slice donorBody 182 4)))))) = slice donorBody 80 106 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donorBody 80 106) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (bounds6 M)))))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.CandidateForwardSource.Projection
