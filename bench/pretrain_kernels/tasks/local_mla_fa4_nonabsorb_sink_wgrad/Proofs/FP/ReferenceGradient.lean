import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceDerivativeSource.Cast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceDerivativeSource.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev stages := ReferenceGradientSource.names
private abbrev derivatives := ReferenceDerivativeSource.names
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem merge_scores :
    (ReferenceGradientSource.donorBody.drop 336).take 4 ++
      ((ReferenceGradientSource.donorBody.drop 340).take 5 ++
       (ReferenceGradientSource.donorBody.drop 345).take 5) =
      (ReferenceGradientSource.donorBody.drop 336).take 14 := rfl

attribute [local irreducible] relabel ReferenceGradientReadback.evaluate Kernels.original in
private theorem scores (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice 345 14) s t := by
  let seed := relabel stages.symm s
  obtain ⟨a, dot⟩ := ReferenceGradientDot.execute (machine rest) seed
  let b := (ReferenceGradientReadback.evaluate (machine rest) 264192 .expand a).val
  let c := (ReferenceGradientReadback.evaluate (machine rest) 264192 .widen b).val
  have expanded := ReferenceGradientReadback.execute (machine rest) .expand a
  have widened := ReferenceGradientReadback.execute (machine rest) .widen b
  exact ⟨relabel stages c, ReferenceGradientSource.Scores.transport (arithmetic rest) s c
    (pin (dot.concat (expanded.concat widened)) merge_scores)⟩

private theorem partition :
    slice 328 5 ++ (slice 333 8 ++ (slice 341 4 ++ slice 345 14)) = slice 328 31 := rfl

attribute [local irreducible] relabel Kernels.original in
private theorem before_derivative (rest : Algebra Word) (s : State Word)
    (known : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) limits (slice 328 31) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  obtain ⟨a, castRun, _⟩ := ReferenceProbabilityCast.execute rest (relabel derivatives.symm s)
    (source_memory (names := derivatives) (by decide +kernel) known)
  let b := relabel derivatives a
  have cast := ReferenceDerivativeSource.Cast.transport (arithmetic rest) s a castRun
  obtain ⟨c, projected⟩ := ReferenceGradientProjection.execute (machine rest) (relabel stages.symm b)
  let d := relabel stages c
  have projection := ReferenceGradientSource.Projection.transport (arithmetic rest) b c projected
  obtain ⟨e, valueRun⟩ := ReferenceValueAdjoint.execute (machine rest) d
  obtain ⟨t, scoreRun⟩ := scores rest e
  have ran := pin (cast.concat (projection.concat (valueRun.concat scoreRun))) partition
  have read := preserved (arithmetic rest) "vsoftmax" 0 _ (by decide +kernel) s t ran.ran
  exact ⟨t, ran, read.trans (known 0 (by decide))⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (body.take 374) s t ∧
      t.mem "vto_copy_26" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, forward, probabilities⟩ := ReferenceForward.execute (withKeyWidth rest) s input
  obtain ⟨b, stagesRun, known⟩ := before_derivative rest a probabilities
  have atSeed : (relabel derivatives.symm b).mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem derivatives.symm b "vsoftmax" 0).trans known
  obtain ⟨t, adjoint, word⟩ := ReferenceSoftmaxAdjoint.execute rest (relabel derivatives.symm b) atSeed
  have ran := ReferenceDerivativeSource.Derivative.transport (arithmetic rest) b t adjoint
  have first := concatenate_prefix (body := body) (offset := 328) (count := 31) forward stagesRun
  exact ⟨relabel derivatives t,
    concatenate_prefix (body := body) (offset := 359) (count := 15) first ran,
    (relabel_mem derivatives t "vto_copy_26" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradient
