import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceStemSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource.Projection

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 90 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 107 17) := by
  prove_bound_transfer capacity

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 124 17) := by
  prove_bound_transfer capacity

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 141 17) := by
  prove_bound_transfer capacity

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 158 17) := by
  prove_bound_transfer capacity

private theorem bounds5 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 175 17) := by
  prove_bound_transfer capacity

private theorem bounds6 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 192 17) := by
  prove_bound_transfer capacity

private theorem bounds7 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 209 17) := by
  prove_bound_transfer capacity

private theorem bounds8 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 226 17) := by
  prove_bound_transfer capacity

private theorem bounds9 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 243 17) := by
  prove_bound_transfer capacity

private theorem bounds10 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 260 17) := by
  prove_bound_transfer capacity

private theorem bounds11 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 277 6) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 90 17 ++ (slice donorBody 107 17 ++ (slice donorBody 124 17 ++ (slice donorBody 141 17 ++ (slice donorBody 158 17 ++ (slice donorBody 175 17 ++ (slice donorBody 192 17 ++ (slice donorBody 209 17 ++ (slice donorBody 226 17 ++ (slice donorBody 243 17 ++ (slice donorBody 260 17 ++ (slice donorBody 277 6))))))))))) = slice donorBody 90 193 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 90 193) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (bounds11 M))))))))))))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource.Projection
