import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceGradientTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open Arithmetic (withBf16Add withBf16Negate)
open ReferenceFrontSource (targetBody limits)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 8200000

abbrev backend (rest : Algebra Word) := arithmetic (withBf16Add (withBf16Negate rest))

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let configured := withBf16Add (withBf16Negate rest)
  obtain ⟨a, forward, inf, _⟩ := ReferenceForward.execute configured s inputs
  obtain ⟨b, adjoint, gradient⟩ := ReferenceAdjoint.execute configured a inf
  obtain ⟨c, firstDot, gradientDot⟩ := ReferenceFirstDot.execute configured b gradient
  obtain ⟨d, tail, inputGradient⟩ := ReferenceGradientTail.execute configured c gradientDot
  obtain ⟨t, stored, seen⟩ := OutputStore.original (withBf16Negate rest) d inputGradient
  have throughAdjoint := concatenate_prefix (body := targetBody) (offset := 297) (count := 62) forward adjoint
  have throughDot := concatenate_prefix (body := targetBody) (offset := 359) (count := 4) throughAdjoint firstDot
  have throughGradient := concatenate_prefix (body := targetBody) (offset := 363) (count := 299) throughDot tail
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 662) throughGradient stored, seen⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceExecution
