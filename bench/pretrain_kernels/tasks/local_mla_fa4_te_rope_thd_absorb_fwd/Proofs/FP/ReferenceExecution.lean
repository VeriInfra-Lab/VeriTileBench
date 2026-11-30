import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceAttentionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open AttentionPrefixFrame (keep extend)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private abbrev limits := BufferBounds.bounds

private abbrev body := SourceLayout.referenceBody

private theorem surface (shifted : Bool) : (body shifted).take 440 = body shifted := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.referenceBody in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (TrigonometricProfile.backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (input : Inputs s) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits (body shifted) s t ∧
      t.mem "out" 0 = bf nan16 := by
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
    (TrigonometricProfile.withSincos rest)
  let m := TrigonometricProfile.primitive rest
  obtain ⟨a, runA, prepared⟩ := ReferenceAttentionPrefix.execute rest shifted s divisor input
  obtain ⟨b, runB, score⟩ := ReferenceScore.execute m shifted a limits prepared.query prepared.key
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, runC, probability⟩ := ReferenceLogits.execute base shifted b score
    (keep runB (by cases shifted <;> decide +kernel) prepared.mask)
  have scored := runB.concat runC
  obtain ⟨t, runT, out⟩ := ReferenceValue.execute m shifted c (probability 0 (by decide))
    (keep scored (by cases shifted <;> decide +kernel) prepared.keyValue)
    (keep scored (by cases shifted <;> decide +kernel) prepared.outputWeight)
  have at393 := extend 389 4 runA runB
  have at419 := extend 393 26 at393 runC
  have at440 := extend 419 21 at419 runT
  exact ⟨t, TraceSources.pin at440 (surface shifted), out⟩

#axiomsClean surface
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.ReferenceExecution
