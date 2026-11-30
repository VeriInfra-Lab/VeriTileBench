import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceHeadDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 12000000

private abbrev body := Kernels.original.surfaceBody

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (body.take 456) s t ∧
      t.mem "vbmm_4" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, projections, _, probability⟩ := ReferencePreparation.execute rest s inputs divisor
  obtain ⟨b, bridge, weight⟩ := ReferenceBackwardBridge.execute rest a probability
  obtain ⟨c, softmax, derivative⟩ := ReferenceSoftmaxAdjoint.execute rest b weight
  obtain ⟨d, scale, weighted⟩ := ReferenceTailScale.execute rest c derivative
  obtain ⟨t, heads, readback⟩ := ReferenceHeadDot.execute (primitive rest) d weighted
  have throughBridge := concatenate_prefix (body := body) (offset := 411) (count := 21) projections bridge
  have throughSoftmax := concatenate_prefix (body := body) (offset := 432) (count := 15) throughBridge softmax
  have throughScale := concatenate_prefix (body := body) (offset := 447) (count := 5) throughSoftmax scale
  exact ⟨t, concatenate_prefix (body := body) (offset := 452) (count := 4) throughScale heads, readback⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceAdjoint

