import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAttentionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLaterSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateHeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateExecution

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

private abbrev body := SourceLayout.candidateBody

private theorem surface (shifted : Bool) : (body shifted).take 585 = body shifted := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.candidateBody
  CandidateOutputJoin.evaluate CandidateOutputStore.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (divisor : (TrigonometricProfile.backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (input : Inputs s) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits (body shifted) s t ∧
      t.mem "out" 0 = bf plus16 := by
  let base := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile
    (TrigonometricProfile.withSincos rest)
  let m := TrigonometricProfile.primitive rest
  obtain ⟨a, runA, prepared⟩ := CandidateAttentionPrefix.execute rest shifted s divisor input
  obtain ⟨b, runB, first⟩ := CandidateFirstAttention.execute base shifted a
    prepared.rotary prepared.latent prepared.values
  obtain ⟨c, runC, values⟩ := CandidateLaterSegments.execute m shifted b first
  let join := CandidateOutputJoin.evaluate m 524288 c
  let e := join.val
  have runE := TraceSources.pin
    (show Trace (model m) limits (CandidateOutputJoin.code 524288).surfaceBody c e from
      ⟨join.property, CandidateOutputJoin.safe m 524288 c limits (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputJoin.source shifted)
  have joined := CandidateOutputJoin.words m 524288 c (by decide) values
  have afterPrefix := runB.concat (runC.concat runE)
  obtain ⟨f, runF, heads, _⟩ := CandidateHeadOutput.execute m shifted limits e joined
    (keep afterPrefix (by cases shifted <;> decide +kernel) prepared.keyHeads)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨g, runG, _, zero⟩ := CandidateOutputProjection.execute m shifted limits f heads
    (keep (afterPrefix.concat runF) (by cases shifted <;> decide +kernel) prepared.outputWeight)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let store := CandidateOutputStore.evaluate m 65536 g
  let t := store.val
  have runT := TraceSources.pin
    (show Trace (model m) limits (CandidateOutputStore.code 65536).surfaceBody g t from
      ⟨store.property, CandidateOutputStore.safe m 65536 g limits
        (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputStore.source shifted)
  have at398 := extend 347 51 runA runB
  have at564 := extend 398 166 at398 runC
  have at569 := extend 564 5 at564 runE
  have at573 := extend 569 4 at569 runF
  have at581 := extend 573 8 at573 runG
  have at585 := extend 581 4 at581 runT
  exact ⟨t, TraceSources.pin at585 (surface shifted),
    CandidateOutputStore.words m 65536 g zero (by decide)⟩

#axiomsClean surface
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateExecution
