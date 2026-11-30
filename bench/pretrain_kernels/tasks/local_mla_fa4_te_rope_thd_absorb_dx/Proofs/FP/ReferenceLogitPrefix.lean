import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceAttentionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceScore
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferenceValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.ReferenceLogitPrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (backend primitive withSincos)
open TraceSources (pin)
open AttentionPrefixFrame (keep)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 19000000

private abbrev caps := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev body := SourceLayout.referenceBody
private abbrev chunk (shifted : Bool) (start count : Nat) := ((body shifted).drop start).take count

private theorem layout (shifted : Bool) :
    (body shifted).take 389 ++ (chunk shifted 389 4 ++ (chunk shifted 393 26 ++ chunk shifted 419 5)) =
      (body shifted).take 424 := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.referenceBody ReferenceValue.Convert.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) caps ((body shifted).take 424) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let m := primitive rest
  let algo := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)
  obtain ⟨a, initial, data⟩ := ReferenceAttentionPrefix.execute rest shifted s divisor input
  obtain ⟨b, scoreRun, score⟩ := ReferenceScore.execute m shifted a caps data.query data.key
    (by cases shifted <;> decide +kernel) (by cases shifted <;> decide +kernel)
    (by cases shifted <;> decide +kernel)
  obtain ⟨c, logits, probabilities⟩ := ReferenceLogits.execute algo shifted b score
    (keep scoreRun (by cases shifted <;> decide +kernel) data.mask)
  let t := ReferenceValue.Convert.evaluate m 131072 c
  have tail : Trace (backend rest) caps (chunk shifted 419 5) c t.val :=
    pin ⟨t.property, ReferenceValue.Convert.safe m 131072 c caps
      (by decide +kernel) (by decide) (by decide +kernel)⟩ (ReferenceValue.Convert.source shifted)
  have first := keep tail (by cases shifted <;> decide +kernel) probabilities
  exact ⟨t.val, pin (initial.concat (scoreRun.concat (logits.concat tail))) (layout shifted),
    first 0 (by decide)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.ReferenceLogitPrefix
