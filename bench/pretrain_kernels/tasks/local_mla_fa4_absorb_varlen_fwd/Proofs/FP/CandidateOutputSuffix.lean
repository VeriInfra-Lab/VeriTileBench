import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAttentionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateLaterSegments
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateHeadOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateOutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateOutputSuffix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model bf)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_te_rope_thd_absorb_fwd
open AttentionPrefixFrame (keep)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds

private abbrev body := SourceLayout.candidateBody

private theorem layout :
    ((body Bool.false).drop 564).take 5 ++ (((body Bool.false).drop 569).take 4 ++
      (((body Bool.false).drop 573).take 8 ++ ((body Bool.false).drop 581).take 4)) =
    (body Bool.false).drop 564 := rfl

attribute [local irreducible] SourceLayout.candidateBody
  CandidateOutputJoin.evaluate CandidateOutputStore.evaluate in
theorem execute (rest : Algebra Word) (c : State Word)
    (values : FirstCandidateValues.FirstValueRows c)
    (key : MemoryAs c "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16)))
    (weight : MemoryAs c "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (TrigonometricProfile.backend rest) limits ((body Bool.false).drop 564) c t ∧
      t.mem "out" 0 = bf plus16 := by
  let shifted := Bool.false
  let m := TrigonometricProfile.primitive rest
  let join := CandidateOutputJoin.evaluate m 524288 c
  let e := join.val
  have runE := TraceSources.pin
    (show Trace (model m) limits (CandidateOutputJoin.code 524288).surfaceBody c e from
      ⟨join.property, CandidateOutputJoin.safe m 524288 c limits (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputJoin.source shifted)
  have joined := CandidateOutputJoin.words m 524288 c (by decide) values
  obtain ⟨f, runF, heads, _⟩ := CandidateHeadOutput.execute m shifted limits e joined
    (keep runE (by decide +kernel) key)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨g, runG, _, zero⟩ := CandidateOutputProjection.execute m shifted limits f heads
    (keep (runE.concat runF) (by decide +kernel) weight)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let store := CandidateOutputStore.evaluate m 65536 g
  let t := store.val
  have runT := TraceSources.pin
    (show Trace (model m) limits (CandidateOutputStore.code 65536).surfaceBody g t from
      ⟨store.property, CandidateOutputStore.safe m 65536 g limits
        (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateOutputStore.source shifted)
  exact ⟨t, TraceSources.pin (runE.concat (runF.concat (runG.concat runT))) layout,
    CandidateOutputStore.words m 65536 g zero (by decide)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateOutputSuffix
