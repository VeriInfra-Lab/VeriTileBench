import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceKeySource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceTailScale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceHeadDotWord
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceDerivativePair.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceDerivativeSource.Cast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceDerivativeSource.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceGradientSource.Scores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilityCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjoint

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceDerivative

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_nonabsorb_sink_wgrad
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

private abbrev body := local_mla_fa4_nonabsorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_nonabsorb_sink_wgrad.WitnessInput.bounds
private abbrev stages := ReferenceGradientSource.names
private abbrev derivatives := ReferenceDerivativeSource.names
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem merge_scores :
    (ReferenceGradientSource.donorBody.drop 336).take 4 ++
      ((ReferenceGradientSource.donorBody.drop 340).take 5 ++
       (ReferenceGradientSource.donorBody.drop 345).take 5) =
      (ReferenceGradientSource.donorBody.drop 336).take 14 := rfl

attribute [local irreducible] relabel ReferenceGradientReadback.evaluate local_mla_fa4_nonabsorb_sink_wgrad.Kernels.original in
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


open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)

private abbrev nan := bf (FP.Value.qNaN .bf16)

attribute [local irreducible] relabel in
private theorem donor (rest : Algebra Word) (s : State Word) (known : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) limits (slice 333 50) s t ∧ t.mem "vbmm_4" 0 = nan := by
  let M := arithmetic rest
  obtain ⟨p, projected⟩ := ReferenceGradientProjection.execute (machine rest) (relabel stages.symm s)
  let a := relabel stages p
  have ra := ReferenceGradientSource.Projection.transport M s p projected
  obtain ⟨b, rb⟩ := ReferenceValueAdjoint.execute (machine rest) a
  obtain ⟨c, rc⟩ := scores rest b
  have before := next 333 8 4 ra rb
  have before := next 333 12 14 before rc
  have raw : c.mem "vsoftmax" 0 = fp nan32 :=
    (preserved M "vsoftmax" 0 _ (by decide +kernel) s c before.ran).trans known
  have word : (relabel derivatives.symm c).mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem derivatives.symm c "vsoftmax" 0).trans raw
  obtain ⟨d, diff, narrowed⟩ := ReferenceSoftmaxAdjoint.execute rest (relabel derivatives.symm c) word
  let e := relabel derivatives d
  have rd := ReferenceDerivativeSource.Derivative.transport M c d diff
  have before := next 333 26 15 before rd
  have value : e.mem "vto_copy_26" 0 = nan :=
    (relabel_mem derivatives d "vto_copy_26" 0).trans narrowed
  obtain ⟨f, rf, scaled⟩ := ReferenceTailScale.execute rest e value
  let names := ReferenceKeySource.names
  have key : (relabel names.symm f).mem "vmul_20" 0 = nan :=
    (relabel_mem names.symm f "vmul_21" 0).trans scaled
  obtain ⟨t, dot, result⟩ := local_mla_fa4_absorb_dx.ReferenceHeadDotWord.execute
    (machine rest) (relabel names.symm f) key
  have rt := ReferenceKeySource.Key.transport M f t dot
  have before := next 333 41 5 before rf
  exact ⟨relabel names t, next 333 46 4 before rt, (relabel_mem names t "vbmm_4" 0).trans result⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (known : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) ReferenceDerivativePair.limits
      (ReferenceDerivativePair.slice ReferenceDerivativePair.targetBody 333 50) s t ∧
      t.mem "vbmm_4" 0 = nan := by
  let names := ReferenceDerivativePair.names
  have start : (relabel names.symm s).mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem names.symm s "vsoftmax" 0).trans known
  obtain ⟨t, ran, word⟩ := donor rest (relabel names.symm s) start
  have actual := ReferenceDerivativePair.Block.transport (arithmetic rest) s t ran
  exact ⟨relabel names t, actual, (relabel_mem names t "vbmm_4" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferenceDerivative
