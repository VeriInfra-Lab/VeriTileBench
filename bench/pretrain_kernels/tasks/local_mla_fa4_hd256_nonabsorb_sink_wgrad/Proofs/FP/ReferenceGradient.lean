import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Values
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Gradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.KeyAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceGradientSource (slice limits former donorBody targetBody names)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 13000000

private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem through_values :
    slice donorBody 328 5 ++ (slice donorBody 333 8 ++ slice donorBody 341 4) =
      slice donorBody 328 17 := rfl

private theorem through_softmax :
    slice donorBody 345 4 ++ (slice donorBody 349 5 ++ (slice donorBody 354 5 ++ slice donorBody 359 15)) =
      slice donorBody 345 29 := rfl

private theorem after_scale : slice donorBody 374 5 ++ slice donorBody 379 4 =
    slice donorBody 374 9 := rfl

private theorem final_layout (body : List ComputeStmt) :
    slice body 328 17 ++ (slice body 345 29 ++ (slice body 374 9 ++ slice body 383 5)) =
      slice body 328 60 := by
  unfold slice
  rw [← List.drop_drop (i := 9) (j := 374), ← List.take_add]
  rw [← List.drop_drop (i := 29) (j := 345), ← List.take_add]
  rw [← List.drop_drop (i := 17) (j := 328), ← List.take_add]

private theorem transport (M : Algebra Word) (s t : State Word)
    (prior : Trace M former (slice donorBody 328 60) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 328 60) s (relabel names t) :=
  ReferenceGradientSource.transfer M _ _ s t
    (final_layout donorBody ▸ final_layout targetBody ▸
      ReferenceGradientSource.join ReferenceGradientSource.Values.correspondence
        (ReferenceGradientSource.join ReferenceGradientSource.Gradient.correspondence
          (ReferenceGradientSource.join ReferenceGradientSource.KeyAdjoint.correspondence ReferenceGradientSource.Join.correspondence)))
    (final_layout donorBody ▸ append (ReferenceGradientSource.Values.bounded M)
      (append (ReferenceGradientSource.Gradient.bounded M)
        (append (ReferenceGradientSource.KeyAdjoint.bounded M) (ReferenceGradientSource.Join.bounded M)))) prior

attribute [local irreducible] relabel Kernels.original ReferenceGradientReadback.evaluate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 388) s t ∧ t.mem "vcat_5" 0 = nan := by
  obtain ⟨a, initial, probabilities⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceProbabilities.execute (withKeyWidth rest) s input
  let seed := relabel names.symm a
  have softmax : MemoryAs seed "vsoftmax" 264192 (fun _ => fp (FP.Value.qNaN .fp32)) :=
    source_memory (names := names) (source := "vsoftmax") (by decide +kernel) probabilities
  obtain ⟨b, castRun, _⟩ := ReferenceProbabilityCast.execute rest seed softmax
  obtain ⟨c, projection⟩ := local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities.project rest b
  obtain ⟨d, values⟩ := ReferenceValueAdjoint.execute (machine rest) c
  have throughValues := pin (castRun.concat (projection.concat values)) through_values
  obtain ⟨e, dot⟩ := ReferenceScoreAdjoint.execute rest d
  let f := (ReferenceGradientReadback.evaluate (machine rest) 264192 .expand e).val
  let g := (ReferenceGradientReadback.evaluate (machine rest) 264192 .widen f).val
  have expanded := ReferenceGradientReadback.execute (machine rest) .expand e
  have widened := ReferenceGradientReadback.execute (machine rest) .widen f
  have pointwise := throughValues.concat (dot.concat (expanded.concat widened))
  have word : g.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32) :=
    (preserved (arithmetic rest) "vsoftmax" 0 _ (by decide +kernel) seed g pointwise.ran).trans
      (softmax 0 (by decide))
  obtain ⟨h, backward, grad⟩ := ReferenceSoftmaxAdjoint.execute rest g word
  have throughGrad := pin (dot.concat (expanded.concat (widened.concat backward))) through_softmax
  obtain ⟨j, scale, scaled⟩ := ReferenceWeightBoundaryWords.scale rest h grad
  obtain ⟨k, adjoint, key⟩ := ReferenceKeyAdjointWord.execute (machine rest) j scaled
  have throughKey := pin (scale.concat adjoint) after_scale
  obtain ⟨t, packed, found⟩ := ReferenceWeightBoundaryWords.join rest k key
  have donorRun := pin (throughValues.concat (throughGrad.concat (throughKey.concat packed))) (final_layout donorBody)
  have executed := transport (arithmetic rest) a t donorRun
  exact ⟨relabel names t,
    concatenate_prefix (body := targetBody) (offset := 328) (count := 60) initial executed,
    (relabel_mem names t "vcat_5" 0).trans found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceGradient
