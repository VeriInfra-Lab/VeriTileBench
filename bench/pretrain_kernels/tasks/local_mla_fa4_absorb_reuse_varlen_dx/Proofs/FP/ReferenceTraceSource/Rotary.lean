import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource.Rotary

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem bounds0 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 456 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 473 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 490 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 507 17) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 524 17) := by
  prove_bound_transfer capacity

private theorem bounds5 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 541 17) := by
  prove_bound_transfer capacity

private theorem bounds6 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 558 17) := by
  prove_bound_transfer capacity

private theorem bounds7 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 575 9) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 456 17 ++ (slice donorBody 473 17 ++ (slice donorBody 490 17 ++ (slice donorBody 507 17 ++ (slice donorBody 524 17 ++ (slice donorBody 541 17 ++ (slice donorBody 558 17 ++ (slice donorBody 575 9))))))) = slice donorBody 456 128 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donorBody 456 128) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (bounds7 M))))))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource.Rotary
