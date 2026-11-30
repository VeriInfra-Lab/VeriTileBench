import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceStemSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource.Scoring

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 283 17) := by
  prove_bound_transfer capacity

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 300 7) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 283 17 ++ (slice donorBody 300 7) = slice donorBody 283 24 := rfl

theorem bounded (M : Algebra Word) :
    Transfers M former (limits) (slice donorBody 283 24) :=
  donorBody_layout ▸ (append (bounds0 M) (bounds1 M))

#axiomsClean bounded
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceStemSource.Scoring
