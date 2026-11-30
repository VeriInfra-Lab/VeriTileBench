import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceStem
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceNormalizationSource.Normalize
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceTailSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceTailSource.Normalizers
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dx.Proofs.FP.ReferenceTailSource.Output
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic normalize)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceTailSource (slice donorBody targetBody former limits names)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 18000000

private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))
abbrev backend (rest : Algebra Word) := arithmetic (configured rest)

private theorem store_layout : slice donorBody 662 9 = donorBody.drop 662 := rfl

private theorem donor_layout :
    slice donorBody 363 110 ++ (slice donorBody 473 110 ++ slice donorBody 583 88) =
      donorBody.drop 363 := rfl

private theorem target_layout :
    slice targetBody 383 110 ++ (slice targetBody 493 110 ++ slice targetBody 603 88) =
      targetBody.drop 383 := rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
private theorem tail_arithmetic (rest : Algebra Word) (s : State Word) (word : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) former (donorBody.drop 363) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, gradients, grad⟩ := ReferenceGradientTail.execute (configured rest) s word
  obtain ⟨t, stored, seen⟩ := local_mla_fa4_hd256_absorb_dx.OutputStore.original
    (withBf16Negate (withLiterals rest)) a grad
  have writeback := pin (ReferenceTailTransfer.at662 stored) store_layout
  have layout : slice donorBody 363 299 ++ donorBody.drop 662 = donorBody.drop 363 := by
    unfold slice
    rw [← List.drop_drop (i := 299) (j := 363), List.take_append_drop]
  exact ⟨t, pin (gradients.concat writeback) layout, seen⟩

attribute [local irreducible] Kernels.original relabel in
private theorem finish (rest : Algebra Word) (s : State Word) (word : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 383) s t ∧ t.mem "out" 0 = nan := by
  let M := backend rest
  have seed : (relabel names.symm s).mem "vbmm_4" 0 = nan :=
    (relabel_mem names.symm s "vbmm_4" 0).trans word
  obtain ⟨t, ran, result⟩ := tail_arithmetic rest (relabel names.symm s) seed
  open ReferenceTailSource in
  have binding : ProgramCorrespondence names (donorBody.drop 363) (targetBody.drop 383) := by
    rw [← donor_layout, ← target_layout]
    exact join Rotary.correspondence (join Normalizers.correspondence Output.correspondence)
  have valid : Transfers M former (sourceBounds names limits) (donorBody.drop 363) := by
    rw [← donor_layout]
    exact append (Rotary.bounded M) (append (Normalizers.bounded M) (Output.bounded M))
  exact ⟨relabel names t, transfer M _ _ s t binding valid ran, (relabel_mem names t "out" 0).trans result⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = nan := by
  let M := backend rest
  let cfg := configured rest
  obtain ⟨a, stem, scores, sinks⟩ := ReferenceStem.execute cfg s inputs sink
  let map := ReferenceNormalizationSource.names
  obtain ⟨b, probability, words⟩ := normalize cfg (relabel map.symm a)
    (source_memory (names := map) (by decide +kernel) scores)
    (source_memory (names := map) (by decide +kernel) sinks)
  let c := relabel map b
  have normalized := ReferenceNormalizationSource.Normalize.transport M a b probability
  obtain ⟨d, gradient, first⟩ := ReferenceGradient.execute cfg c
    (target_memory (names := map) (by decide +kernel) words)
  obtain ⟨t, output, result⟩ := finish rest d first
  have complete := concatenate_prefix (body := targetBody) (offset := 307) (count := 21) stem normalized
  have atTail := concatenate_prefix (body := targetBody) (offset := 328) (count := 55) complete gradient
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 383) atTail output, result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dx.ReferenceExecution
