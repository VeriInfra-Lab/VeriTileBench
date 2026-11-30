import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend primitive)
open ReferenceBackwardSource

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
abbrev arithmetic (rest : Algebra Word) := backend (withKeyWidth rest)

attribute [local irreducible] relabel Kernels.original in
theorem normalize (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (arithmetic rest) limits (slice 307 21) s t ∧
      MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32) := by
  let configured := withKeyWidth rest
  let seed := relabel Probabilities.names.symm s
  obtain ⟨t, ran, probabilities⟩ := local_mla_fa4_absorb_sink_dsink.ReferenceProbabilities.execute
    (withBf16Sums configured) seed
    (source_memory (names := Probabilities.names) (source := "vadd_6") (by decide +kernel) scores)
    (source_memory (names := Probabilities.names) (source := "vto_copy_18") (by decide +kernel) sinks)
  exact ⟨relabel Probabilities.names t,
    Probabilities.transport (arithmetic rest) s t ran,
    target_memory (names := Probabilities.names) (target := "vsoftmax") (by decide +kernel) probabilities⟩

attribute [local irreducible] relabel Kernels.original in
theorem project (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice 333 8) s t := by
  let seed := relabel Projection.names.symm s
  obtain ⟨t, ran⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceGradientProjection.execute
    (withBf16Sums (primitive (withKeyWidth rest))) seed
  exact ⟨relabel Projection.names t, Projection.transport (arithmetic rest) s t ran⟩

#axiomsClean normalize
#axiomsClean project
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities
