import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceBackwardBridge
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceSoftmaxAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceGradientPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model witnessRest)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessBounds.bounds
private abbrev configured (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)

private theorem backend_agreement (rest : Algebra Word) :
    ReferencePrefix.backend (configured rest) = arithmetic rest := by
  exact (local_mla_fa4_absorb_sink_fwd.Model.sink_model (withBf16Sums rest)).symm.trans
    (local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth rest))

private theorem softmax_retained {s t : State Word} {M : Algebra Word}
    (before : s.mem "vsoftmax" 0 = fp nan32)
    (ran : Trace M limits ((body.drop 318).take 21) s t) :
    t.mem "vsoftmax" 0 = fp nan32 :=
  (preserved M "vsoftmax" 0 _ (by decide +kernel) s t ran.ran).trans before

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (body.take 359) s t ∧
      t.mem "vmul_20" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, forward, probabilities, _⟩ := ReferencePrefix.execute (configured rest) s input
  have normalized := Eq.mp
    (congrArg (fun M => Trace M limits (body.take 318) s a) (backend_agreement rest)) forward
  obtain ⟨b, bridge⟩ := ReferenceBackwardBridge.execute rest a
  obtain ⟨c, adjoint, nonfinite⟩ := ReferenceSoftmaxAdjoint.execute rest b
    (softmax_retained (probabilities 0 (by decide)) bridge)
  obtain ⟨t, scaled, found⟩ := ReferenceTailScale.execute rest c nonfinite
  have throughBridge := concatenate_prefix (body := body) (offset := 318) (count := 21) normalized bridge
  have throughAdjoint := concatenate_prefix (body := body) (offset := 339) (count := 15) throughBridge adjoint
  exact ⟨t, concatenate_prefix (body := body) (offset := 354) (count := 5) throughAdjoint scaled, found⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceGradientPrefix
