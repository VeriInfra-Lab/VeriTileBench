import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidatePreludeSource.Bounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidatePreludeSource

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
attribute [local irreducible] Transfers

theorem block7 (M : Algebra Word) :
    Transfers M former limits (slice 192 32) := by
  prove_bound_transfer capacity

#axiomsClean block7
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidatePreludeSource
