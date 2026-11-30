import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceGradientPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceHeadDotWord
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceGradientTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 8200000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessBounds.bounds

abbrev backend (rest : Algebra Word) := arithmetic (withBf16Add (withBf16Negate rest))

private theorem layout : (body.drop 662).take 9 = body.drop 662 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let configured := withBf16Add (withBf16Negate rest)
  obtain ⟨b, forwardAndAdjoint, gradient⟩ := ReferenceGradientPrefix.execute configured s inputs
  obtain ⟨c, firstDot, gradientDot⟩ := ReferenceHeadDotWord.execute
    (withBf16Sums (primitive (withKeyWidth configured))) b gradient
  obtain ⟨d, tail, inputGradient⟩ := ReferenceGradientTail.execute configured c gradientDot
  obtain ⟨t, stored, seen⟩ := local_mla_fa4_hd256_absorb_dx.OutputStore.original (withBf16Negate rest) d inputGradient
  have throughDot := concatenate_prefix (body := body) (offset := 359) (count := 4) forwardAndAdjoint firstDot
  have throughGradient := concatenate_prefix (body := body) (offset := 363) (count := 299) throughDot tail
  have writeback := pin (ReferenceTailTransfer.at662 stored) layout
  exact ⟨t, concatenate_tail (body := body) (offset := 662) throughGradient writeback, seen⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceExecution
