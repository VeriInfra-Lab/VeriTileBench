import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAttentionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateFirstSuffix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (primitive backend withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryPack
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.AttentionPrefixFrame (keep)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 17500000

private abbrev limits := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody Bool.false
private abbrev slice (offset width : Nat) := (body.drop offset).take width

private theorem layout :
    slice 320 5 ++ (slice 325 4 ++ (slice 329 5 ++ (slice 334 5 ++ (slice 339 8 ++ slice 347 51)))) =
      slice 320 78 := rfl

private theorem keep_query {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t)
    (check : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_28") = Bool.true)
    (input : CandidateRotaryPack.QueryOrigin s) : CandidateRotaryPack.QueryOrigin t := by
  intro head lane
  obtain ⟨sign, word⟩ := input head lane
  exact ⟨sign, (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved M
    "candidate_vto_copy_28" (head.val * 3072 + lane.val) code check s t ran.ran).trans word⟩

attribute [local irreducible] SourceLayout.candidateBody KeyPack.evaluate CandidateLatentQueryPack.evaluate
  CandidateLatentKeyPack.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : CandidateRotaryPack.QueryOrigin s) (key : ZeroMemory s "candidate_vadd_6" 64)
    (absorbed : MemoryAs s "candidate_vbmm_2" 524288 CandidateAbsorbedQuery.outputWord)
    (normalized : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf keyLatent)) :
    ∃ t, Trace (backend rest) limits (slice 320 78) s t ∧
      FirstCandidateValues.FirstValueRows t := by
  let m := primitive rest
  let base := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)
  let packed := KeyPack.evaluate m 3072 s
  let p := packed.val
  have keyRun : Trace (backend rest) limits (slice 320 5) s p :=
    pin (KeyPack.trace m 3072 s limits (by decide) (by decide +kernel) (by decide +kernel))
      (KeyPack.source Bool.false)
  obtain ⟨d, rotary, rotaryWord, _⟩ := CandidateRotaryScore.execute m Bool.false p
    (keep_query keyRun (by decide +kernel) query) (CandidateRotaryPack.key m 3072 s (by decide) key)
  let qp := CandidateLatentQueryPack.evaluate m 196608 d
  let e := qp.val
  have runQ : Trace (backend rest) limits (CandidateLatentQueryPack.code 196608).surfaceBody d e :=
    ⟨qp.property, CandidateLatentQueryPack.safe m 196608 d limits
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have leftWidened := CandidateLatentQueryPack.words m 196608 d (by decide)
    (keep (keyRun.concat rotary) (by decide +kernel) absorbed)
  let kp := CandidateLatentKeyPack.evaluate m 24576 e
  let f := kp.val
  have runK : Trace (backend rest) limits (CandidateLatentKeyPack.code 24576).surfaceBody e f :=
    ⟨kp.property, CandidateLatentKeyPack.safe m 24576 e limits
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have castQ := pin runQ (CandidateLatentQueryPack.source Bool.false)
  have castK := pin runK (CandidateLatentKeyPack.source Bool.false)
  have beforeKey := keyRun.concat (rotary.concat castQ)
  have rightWidened := CandidateLatentKeyPack.words m 24576 e (by decide)
    (keep beforeKey (by decide +kernel) normalized)
  obtain ⟨a, latent, latentScore, _⟩ := CandidateLatentDot.execute m Bool.false limits f
    (keep castK (by decide +kernel) leftWidened) rightWidened
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have afterRotary := castQ.concat (castK.concat latent)
  have readRotary : CandidateFirstRow.First a "candidate_vbmm_3" (fp VeriTile.Triton.FP.PermuteProbabilityPair.zero32) := by
    intro head
    exact (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved (backend rest)
      "candidate_vbmm_3" (head.val * 2304) _ (by decide +kernel) d a afterRotary.ran).trans (rotaryWord head)
  obtain ⟨t, attended, values⟩ := CandidateFirstAttention.execute base Bool.false a readRotary latentScore
    (keep (beforeKey.concat (castK.concat latent)) (by decide +kernel) normalized)
  exact ⟨t, pin (keyRun.concat (rotary.concat (castQ.concat (castK.concat (latent.concat attended))))) layout,
    values⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateFirstSuffix
