import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.CandidateFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.FirstProbabilitySource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateProbabilityTail

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest model scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow (FirstRow First weight16)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open FirstProbabilitySource (donor body slice)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 20000000

private abbrev limits := FirstProbabilitySource.former
private abbrev targetLimits := FirstProbabilitySource.limits

private theorem keep_score {M : Algebra Word} {s t : State Word} {region : RegionName}
    {word : Cell Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (readonly : code.all (avoids region) = Bool.true)
    (data : First s region word) : First t region word :=
  fun g => (preserved M region (g.val * 2304) code readonly s t ran.ran).trans (data g)

private theorem tailParts :
    slice donor 357 4 ++ (slice donor 361 4 ++ (slice donor 365 4 ++
      (slice donor 369 5 ++ (slice donor 374 11 ++ slice donor 385 5)))) =
      slice donor 357 33 := rfl

attribute [local irreducible] local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody
    CandidateScorePosition.evaluate CandidateScoreRelative.evaluate
    CandidateScorePredicate.evaluate CandidateScoreMask.evaluate CandidateScoreSoftmax.evaluate
    CandidateScoreCast.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (w1 : First s "candidate_vmul_23" (fp CandidateProbabilityWords.scaledScore)) :
    ∃ t, Trace (model (witnessRest rest)) limits (slice donor 357 33) s t ∧
      FirstRow t "candidate_vto_copy_32" 8 (fun j => bf (weight16 j)) := by
  let m := witnessRest rest
  let p2 := CandidateScorePosition.evaluate m 48 s
  let s2 := p2.val
  have r2 := pin
    (show Trace (model m) limits (CandidateScorePosition.code 48).surfaceBody s s2 from
      ⟨p2.property, CandidateScorePosition.safe m 48 s limits (by decide) (by decide +kernel)⟩)
    (CandidateScorePosition.source Bool.false)
  have w2 := CandidateScorePosition.words m 48 s (by decide)
  let p3 := CandidateScoreRelative.evaluate m 48 s2
  let s3 := p3.val
  have r3 := pin
    (show Trace (model m) limits (CandidateScoreRelative.code 48).surfaceBody s2 s3 from
      ⟨p3.property, CandidateScoreRelative.safe m 48 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreRelative.source Bool.false)
  have w3 := CandidateScoreRelative.words m 48 s2 (by decide) w2
  let p4 := CandidateScorePredicate.evaluate m 2304 s3
  let s4 := p4.val
  have r4 := pin
    (show Trace (model m) limits (CandidateScorePredicate.code 2304).surfaceBody s3 s4 from
      ⟨p4.property, CandidateScorePredicate.safe m 2304 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScorePredicate.source Bool.false)
  have w4 := CandidateScorePredicate.words m 2304 s3 (by decide) w3
  let p5 := CandidateScoreMask.evaluate m 18432 s4
  let s5 := p5.val
  have r5 := pin
    (show Trace (model m) limits (CandidateScoreMask.code 18432).surfaceBody s4 s5 from
      ⟨p5.property, CandidateScoreMask.safe m 18432 s4 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreMask.source Bool.false)
  have readyScore := keep_score (r2.concat (r3.concat r4)) (by decide +kernel) w1
  have w5 := local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateFirstRow.mask m s4 18432 (by decide) w4 readyScore
  let p6 := CandidateScoreSoftmax.evaluate m 18432 s5
  let s6 := p6.val
  have r6 := pin
    (show Trace (model m) limits (CandidateScoreSoftmax.code 18432).surfaceBody s5 s6 from
      ⟨p6.property, CandidateScoreSoftmax.safe m 18432 s5 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreSoftmax.source Bool.false)
  have w6 := local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateFirstRow.softmax rest s5 18432 (by decide) w5
  let p7 := CandidateScoreCast.evaluate m 18432 s6
  let s7 := p7.val
  have r7 := pin
    (show Trace (model m) limits (CandidateScoreCast.code 18432).surfaceBody s6 s7 from
      ⟨p7.property, CandidateScoreCast.safe m 18432 s6 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreCast.source Bool.false)
  have w7 := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstRow.narrow m 18432 s6 (by decide) w6
  have prepared := r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7))))
  exact ⟨s7, pin prepared tailParts, w7⟩


#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.CandidateProbabilityTail
