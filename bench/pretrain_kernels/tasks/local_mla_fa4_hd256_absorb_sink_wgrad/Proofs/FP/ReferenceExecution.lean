import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceScoreAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceGradientReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceKeyAdjointWord
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceWeightBoundaryWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionWord

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceExecution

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
open ReferenceProbabilities (arithmetic)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem gradient_layout :
    slice 328 5 ++ (slice 333 8 ++ (slice 341 4 ++
      (slice 345 4 ++ (slice 349 5 ++ slice 354 5)))) = slice 328 31 := rfl

private theorem derivative_layout :
    slice 307 21 ++ (slice 328 31 ++ slice 359 15) = slice 307 67 := rfl

private theorem scaled_layout :
    slice 379 4 ++ (slice 383 5 ++ (slice 388 8 ++ slice 396 4)) = slice 379 21 := rfl

private theorem output_layout : slice 374 5 ++ slice 379 21 = body.drop 374 := rfl

private theorem tail_layout :
    slice 307 67 ++ body.drop 374 = body.drop 307 := rfl

attribute [local irreducible] Kernels.original ReferenceGradientReadback.evaluate in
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

attribute [local irreducible] Kernels.original in
theorem output_from_scaled (rest : Algebra Word) (s : State Word) (word : s.mem "vmul_21" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice 379 21) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨b, adjoint, first⟩ := ReferenceKeyAdjointWord.execute (machine rest) s word
  obtain ⟨c, joinRun, packed⟩ := ReferenceWeightBoundaryWords.join rest b first
  obtain ⟨d, projection, written⟩ := ReferenceWeightProjectionWord.execute (machine rest) c packed
  obtain ⟨t, terminal, result⟩ := ReferenceWeightBoundaryWords.write rest d written
  exact ⟨t, scaled_layout ▸ adjoint.concat (joinRun.concat (projection.concat terminal)), result⟩

attribute [local irreducible] Kernels.original in
private theorem output (rest : Algebra Word) (s : State Word) (word : s.mem "vto_copy_26" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (body.drop 374) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, scale, scaled⟩ := ReferenceWeightBoundaryWords.scale rest s word
  obtain ⟨t, tail, result⟩ := output_from_scaled rest a scaled
  exact ⟨t, output_layout ▸ scale.concat tail, result⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits body s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, attention, scores, saved, _⟩ := ReferenceAttention.execute rest s input sink
  obtain ⟨b, derivative, word⟩ := through_derivative rest a scores saved
  obtain ⟨t, endRun, result⟩ := output rest b word
  exact ⟨t, concatenate_tail (body := body) attention (tail_layout ▸ derivative.concat endRun), result⟩

#axiomsClean output_from_scaled
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceExecution
