import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceWeightSource.Tail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Probability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Upstream
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Activation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Scale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferenceBackwardSource.Join

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32 negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceBackwardSource
  (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private abbrev stage (offset count : Nat) := slice donorBody offset count
private abbrev stages := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.names
private abbrev derivatives := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceDerivativeSource.names
private abbrev keyNames := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceKeySource.names
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev nan := bf (FP.Value.qNaN .bf16)

private theorem merge_scores :
    (local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.donorBody.drop 336).take 4 ++
      ((local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.donorBody.drop 340).take 5 ++
       (local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.donorBody.drop 345).take 5) =
      (local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.donorBody.drop 336).take 14 := rfl

attribute [local irreducible] relabel ReferenceGradientReadback.evaluate local_mla_fa4_nonabsorb_sink_wgrad.Kernels.original in
private theorem scores (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) former (stage 345 14) s t := by
  let seed := relabel stages.symm s
  obtain ⟨a, dot⟩ := ReferenceGradientDot.execute (machine rest) seed
  let b := (ReferenceGradientReadback.evaluate (machine rest) 264192 .expand a).val
  let c := (ReferenceGradientReadback.evaluate (machine rest) 264192 .widen b).val
  have expanded := ReferenceGradientReadback.execute (machine rest) .expand a
  have widened := ReferenceGradientReadback.execute (machine rest) .widen b
  exact ⟨relabel stages c, local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.Scores.transport (arithmetic rest) s c
    (pin (dot.concat (expanded.concat widened)) merge_scores)⟩

private theorem partition :
    stage 328 5 ++ (stage 333 8 ++ (stage 341 4 ++ stage 345 14)) = stage 328 31 := rfl

attribute [local irreducible] relabel local_mla_fa4_nonabsorb_sink_wgrad.Kernels.original in
private theorem before_derivative (rest : Algebra Word) (s : State Word)
    (known : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) former (stage 328 31) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  obtain ⟨a, castRun, _⟩ := ReferenceProbabilityCast.execute rest (relabel derivatives.symm s)
    (source_memory (names := derivatives) (by decide +kernel) known)
  let b := relabel derivatives a
  have cast := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceDerivativeSource.Cast.transport (arithmetic rest) s a castRun
  obtain ⟨c, projected⟩ := ReferenceGradientProjection.execute (machine rest) (relabel stages.symm b)
  let d := relabel stages c
  have projection := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceGradientSource.Projection.transport (arithmetic rest) b c projected
  obtain ⟨e, valueRun⟩ := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceValueAdjoint.execute (machine rest) d
  obtain ⟨t, scoreRun⟩ := scores rest e
  have ran := pin (cast.concat (projection.concat (valueRun.concat scoreRun))) partition
  have read := preserved (arithmetic rest) "vsoftmax" 0 _ (by decide +kernel) s t ran.ran
  exact ⟨t, ran, read.trans (known 0 (by decide))⟩

private theorem numeric_layout :
    stage 328 31 ++ (stage 359 15 ++ (stage 374 5 ++ (stage 379 4 ++ stage 383 5))) = stage 328 60 := rfl

attribute [local irreducible] relabel local_mla_fa4_nonabsorb_sink_wgrad.Kernels.original in
private theorem numeric (rest : Algebra Word) (s : State Word)
    (probability : MemoryAs s "vsoftmax" 264192 (fun _ => fp nan32)) :
    ∃ t, Trace (arithmetic rest) former (stage 328 60) s t ∧ t.mem "vcat_5" 0 = nan := by
  obtain ⟨a, gradientSetup, known⟩ := before_derivative rest s probability
  have atDerivative : (relabel derivatives.symm a).mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem derivatives.symm a "vsoftmax" 0).trans known
  obtain ⟨b, adjoint, narrowed⟩ := ReferenceSoftmaxAdjoint.execute rest (relabel derivatives.symm a) atDerivative
  let c := relabel derivatives b
  have differentiated :=
    local_mla_fa4_nonabsorb_sink_wgrad.ReferenceDerivativeSource.Derivative.transport (arithmetic rest) a b adjoint
  have atScale : c.mem "vto_copy_26" 0 = nan :=
    (relabel_mem derivatives b "vto_copy_26" 0).trans narrowed
  obtain ⟨d, scaled, scaling⟩ := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceTailScale.execute rest c atScale
  have atKey : (relabel keyNames.symm d).mem "vmul_20" 0 = nan :=
    (relabel_mem keyNames.symm d "vmul_21" 0).trans scaling
  obtain ⟨e, dot, key⟩ := local_mla_fa4_absorb_dx.ReferenceHeadDotWord.execute
    (machine rest) (relabel keyNames.symm d) atKey
  let f := relabel keyNames e
  have keyRun := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceKeySource.Key.transport (arithmetic rest) d e dot
  have atJoin : (relabel keyNames.symm f).mem "vbmm_4" 0 = nan :=
    (relabel_mem keyNames.symm f "vbmm_4" 0).trans ((relabel_mem keyNames e "vbmm_4" 0).trans key)
  obtain ⟨g, joined, packed⟩ := local_mla_fa4_absorb_dx.ReferenceDense.Stage473.execute_nan
    rest (relabel keyNames.symm f) atJoin
  have joinRun := local_mla_fa4_nonabsorb_sink_wgrad.ReferenceKeySource.Join.transport (arithmetic rest) f g joined
  exact ⟨relabel keyNames g, pin (gradientSetup.concat (differentiated.concat (scaled.concat (keyRun.concat joinRun))))
      numeric_layout, (relabel_mem keyNames g "vcat_4" 0).trans packed⟩

private theorem layout (p : List ComputeStmt) :
    slice p 328 5 ++ (slice p 333 8 ++ (slice p 341 4 ++ (slice p 345 14 ++ (slice p 359 15 ++
      (slice p 374 5 ++ (slice p 379 4 ++ slice p 383 5)))))) = slice p 328 60 := by
  unfold slice
  rw [← List.drop_drop (i := 4) (j := 379), ← List.take_add,
    ← List.drop_drop (i := 5) (j := 374), ← List.take_add,
    ← List.drop_drop (i := 15) (j := 359), ← List.take_add,
    ← List.drop_drop (i := 14) (j := 345), ← List.take_add,
    ← List.drop_drop (i := 4) (j := 341), ← List.take_add,
    ← List.drop_drop (i := 8) (j := 333), ← List.take_add,
    ← List.drop_drop (i := 5) (j := 328), ← List.take_add]

attribute [local irreducible] Kernels.original relabel in
private theorem gradient (rest : Algebra Word) (s : State Word)
    (probability : ReferenceForward.Words s) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 328 60) s t ∧ t.mem "vcat_5" 0 = nan := by
  let M := arithmetic rest
  obtain ⟨t, ran, packed⟩ := numeric rest (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) probability)
  have binding := join ReferenceBackwardSource.Probability.correspondence
    (join ReferenceBackwardSource.Upstream.correspondence (join ReferenceBackwardSource.Activation.correspondence
      (join ReferenceBackwardSource.Scores.correspondence (join ReferenceBackwardSource.Adjoint.correspondence
        (join ReferenceBackwardSource.Scale.correspondence
          (join ReferenceBackwardSource.Key.correspondence ReferenceBackwardSource.Join.correspondence))))))
  have caps := append (ReferenceBackwardSource.Probability.bounded M)
    (append (ReferenceBackwardSource.Upstream.bounded M) (append (ReferenceBackwardSource.Activation.bounded M)
      (append (ReferenceBackwardSource.Scores.bounded M) (append (ReferenceBackwardSource.Adjoint.bounded M)
        (append (ReferenceBackwardSource.Scale.bounded M)
          (append (ReferenceBackwardSource.Key.bounded M) (ReferenceBackwardSource.Join.bounded M)))))))
  have exactCode : ProgramCorrespondence names (slice donorBody 328 60) (slice targetBody 328 60) := by
    rw [← layout donorBody, ← layout targetBody]
    exact binding
  have valid : Transfers M former (sourceBounds names limits) (slice donorBody 328 60) := by
    rw [← layout donorBody]
    exact caps
  exact ⟨relabel names t, transfer M _ _ s t exactCode valid ran, (relabel_mem names t "vcat_5" 0).trans packed⟩

private theorem weight_layout :
    slice ReferenceWeightSource.donorBody 368 8 ++ slice ReferenceWeightSource.donorBody 376 4 =
      slice ReferenceWeightSource.donorBody 368 12 := rfl

attribute [local irreducible] Kernels.original relabel in
private theorem weight_write (rest : Algebra Word) (s : State Word) (words : s.mem "vcat_5" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 388 12) s t ∧ t.mem "out" 0 = nan := by
  let rename := ReferenceWeightSource.names
  have seed : (relabel rename.symm s).mem "vcat_4" 0 = nan :=
    (relabel_mem rename.symm s "vcat_5" 0).trans words
  obtain ⟨a, projection, result⟩ := local_mla_fa4_absorb_wgrad.ReferenceWeightProjectionWord.execute
    (machine rest) (relabel rename.symm s) seed
  obtain ⟨t, final, seen⟩ := local_mla_fa4_absorb_wgrad.ReferenceWrite.execute rest a result
  exact ⟨relabel rename t, ReferenceWeightSource.Tail.transport (arithmetic rest) s t
    (pin (projection.concat final) weight_layout), (relabel_mem rename t "out" 0).trans seen⟩

private theorem tail_layout :
    slice targetBody 328 60 ++ slice targetBody 388 12 = targetBody.drop 328 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits targetBody s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, forward, probabilities⟩ := ReferenceForward.execute rest s inputs sink
  obtain ⟨b, backward, built⟩ := gradient rest a probabilities
  obtain ⟨t, final, word⟩ := weight_write rest b built
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 328) forward
    (pin (backward.concat final) tail_layout), word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceExecution
