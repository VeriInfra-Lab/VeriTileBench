import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource.Binding

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 400000
attribute [local irreducible] Transfers

attribute [local irreducible] Kernels.original in
theorem bounded (M : Algebra Word) : Transfers M limits (sourceBounds names limits) (reference.take 85) := by
  rw [← layout reference]
  exact VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity0 M)
    (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity1 M)
      (VeriTile.Triton.FP.AbsorbCandidateBounds.append (capacity2 M) (capacity3 M)))


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource
