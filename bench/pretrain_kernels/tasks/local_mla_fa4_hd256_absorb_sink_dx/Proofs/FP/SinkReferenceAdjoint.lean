import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceScoreAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceGradientReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceKeyAdjointWord
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceWeightBoundaryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionWord

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

private abbrev limits := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev body := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem gradient_layout :
    slice 328 5 ++ (slice 333 8 ++ (slice 341 4 ++
      (slice 345 4 ++ (slice 349 5 ++ slice 354 5)))) = slice 328 31 := rfl

private theorem derivative_layout :
    slice 307 21 ++ (slice 328 31 ++ slice 359 15) = slice 307 67 := rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original ReferenceGradientReadback.evaluate in
private theorem through_derivative (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sink : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (arithmetic rest) limits (slice 307 67) s t ∧ t.mem "vto_copy_26" 0 = nan := by
  obtain ⟨a, normalized, probabilities⟩ := ReferenceProbabilities.normalize rest s scores sink
  obtain ⟨b, castRun, _⟩ := ReferenceProbabilityCast.execute rest a probabilities
  obtain ⟨c, projection⟩ := ReferenceProbabilities.project rest b
  obtain ⟨d, valueRun⟩ := ReferenceValueAdjoint.execute (machine rest) c
  obtain ⟨e, scoreRun⟩ := ReferenceScoreAdjoint.execute rest d
  let u := (ReferenceGradientReadback.evaluate (machine rest) 264192 .expand e).val
  let v := (ReferenceGradientReadback.evaluate (machine rest) 264192 .widen u).val
  have expanded := ReferenceGradientReadback.execute (machine rest) .expand e
  have widened := ReferenceGradientReadback.execute (machine rest) .widen u
  have before : Trace (arithmetic rest) limits (slice 328 31) a v :=
    gradient_layout ▸ castRun.concat (projection.concat (valueRun.concat (scoreRun.concat (expanded.concat widened))))
  have word : v.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32) :=
    (preserved (arithmetic rest) "vsoftmax" 0 _ (by decide +kernel) a v before.ran).trans (probabilities 0 (by decide))
  obtain ⟨t, derivative, atOutput⟩ := ReferenceSoftmaxAdjoint.execute rest v word
  exact ⟨t, derivative_layout ▸ normalized.concat (before.concat derivative), atOutput⟩

private theorem adjoint_layout :
    slice 307 67 ++ (slice 374 5 ++ slice 379 4) = slice 307 76 := rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sink : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (arithmetic rest) limits (slice 307 76) s t ∧ t.mem "vbmm_4" 0 = nan := by
  obtain ⟨a, derivative, word⟩ := through_derivative rest s scores sink
  obtain ⟨b, scale, scaled⟩ := ReferenceWeightBoundaryWords.scale rest a word
  obtain ⟨t, dot, result⟩ := ReferenceKeyAdjointWord.execute (machine rest) b scaled
  exact ⟨t, adjoint_layout ▸ derivative.concat (scale.concat dot), result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAdjoint
