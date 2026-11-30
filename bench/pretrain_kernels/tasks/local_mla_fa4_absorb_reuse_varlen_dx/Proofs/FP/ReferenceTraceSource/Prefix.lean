import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource.Prefix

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
    Transfers M former limits (slice donorBody 0 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 17 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 34 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 51 17) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 68 17) := by
  prove_bound_transfer capacity

private theorem bounds5 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 85 17) := by
  prove_bound_transfer capacity

private theorem bounds6 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 102 17) := by
  prove_bound_transfer capacity

private theorem bounds7 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 119 17) := by
  prove_bound_transfer capacity

private theorem bounds8 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 136 17) := by
  prove_bound_transfer capacity

private theorem bounds9 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 153 17) := by
  prove_bound_transfer capacity

private theorem bounds10 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 170 10) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 0 17 ++ (slice donorBody 17 17 ++ (slice donorBody 34 17 ++ (slice donorBody 51 17 ++ (slice donorBody 68 17 ++ (slice donorBody 85 17 ++ (slice donorBody 102 17 ++ (slice donorBody 119 17 ++ (slice donorBody 136 17 ++ (slice donorBody 153 17 ++ (slice donorBody 170 10)))))))))) = slice donorBody 0 180 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donorBody 0 180) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (bounds10 M)))))))))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource.Prefix
