import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceGradientDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceScoreAdjoint

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open ReferenceProbabilities (arithmetic)
open ReferenceBackwardSource.ScoreAdjoint (names transport)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 345).take 4) s t := by
  let seed := relabel names.symm s
  obtain ⟨t, ran⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceGradientDot.execute
    (withBf16Sums (primitive (withKeyWidth rest))) seed
  exact ⟨relabel names t, transport (arithmetic rest) s t ran⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceScoreAdjoint
