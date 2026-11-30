import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ReferenceTraceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource.Projection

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
    Transfers M former limits (slice donorBody 180 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 197 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 214 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 231 17) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 248 17) := by
  prove_bound_transfer capacity

private theorem bounds5 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 265 17) := by
  prove_bound_transfer capacity

private theorem bounds6 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 282 17) := by
  prove_bound_transfer capacity

private theorem bounds7 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 299 17) := by
  prove_bound_transfer capacity

private theorem bounds8 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 316 17) := by
  prove_bound_transfer capacity

private theorem bounds9 (M : Algebra Word) :
    Transfers M former limits (slice donorBody 333 12) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 180 17 ++ (slice donorBody 197 17 ++ (slice donorBody 214 17 ++ (slice donorBody 231 17 ++ (slice donorBody 248 17 ++ (slice donorBody 265 17 ++ (slice donorBody 282 17 ++ (slice donorBody 299 17 ++ (slice donorBody 316 17 ++ (slice donorBody 333 12))))))))) = slice donorBody 180 165 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former limits (slice donorBody 180 165) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (bounds9 M))))))))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReferenceTraceSource.Projection
