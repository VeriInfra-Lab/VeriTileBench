import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightProjectionWord
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWrite

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 8000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev nan := bf (FP.Value.qNaN .bf16)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (arithmetic rest) limits body s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, gradients, atInput⟩ := ReferenceGradient.execute rest s input
  obtain ⟨b, projected, atOutput⟩ := ReferenceWeightProjectionWord.execute
    (withBf16Sums (primitive (withKeyWidth rest))) a atInput
  obtain ⟨t, written, found⟩ := ReferenceWrite.execute (withBf16Sums (primitive (withKeyWidth rest))) b atOutput
  have before := concatenate_prefix (body := body) (offset := 388) (count := 8) gradients projected
  exact ⟨t, concatenate_tail (body := body) (offset := 396) before written, found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceExecution
