import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScorePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateScoreRelative
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.AttentionPrefixFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FirstCandidateValues

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest model scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateFirstRow (First)
open AttentionPrefixFrame (keep)
open TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidateBody

private theorem keep_score {M : Algebra Word} {s t : State Word} {region : RegionName}
    {word : Cell Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (readonly : code.all (avoids region) = Bool.true)
    (data : First s region word) : First t region word :=
  fun g => (preserved M region (g.val * 2304) code readonly s t ran.ran).trans (data g)

private theorem probability_partition (shifted : Bool) :
    ((body shifted).drop 352).take 5 ++ (((body shifted).drop 357).take 4 ++ (((body shifted).drop 361).take 4 ++ (((body shifted).drop 365).take 4 ++ (((body shifted).drop 369).take 5 ++ (((body shifted).drop 374).take 11 ++ (((body shifted).drop 385).take 5)))))) =
      ((body shifted).drop 352).take 38 := by
  cases shifted <;> rfl

private theorem partition (shifted : Bool) :
    ((body shifted).drop 347).take 5 ++
      (((body shifted).drop 352).take 38 ++ ((body shifted).drop 390).take 8) =
      ((body shifted).drop 347).take 51 := by
  cases shifted <;> rfl

attribute [local irreducible] SourceLayout.candidateBody
  CandidateScoreScale.evaluate CandidateScorePosition.evaluate CandidateScoreRelative.evaluate
  CandidateScorePredicate.evaluate CandidateScoreMask.evaluate CandidateScoreSoftmax.evaluate
  CandidateScoreCast.evaluate in
theorem probabilities (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (initial : First s "candidate_vadd_7" (fp scoreWord)) :
    ∃ t, Trace (model (witnessRest rest)) limits ((body shifted).drop 352 |>.take 38) s t ∧
      CandidateFirstRow.FirstRow t "candidate_vto_copy_32" 8 (fun j => bf (CandidateFirstRow.weight16 j)) := by
  let m := witnessRest rest
  let p1 := CandidateScoreScale.evaluate m 18432 s
  let s1 := p1.val
  have r1 := pin
    (show Trace (model m) limits (CandidateScoreScale.code 18432).surfaceBody s s1 from
      ⟨p1.property, CandidateScoreScale.safe m 18432 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreScale.source shifted)
  have w1 := CandidateFirstRow.scale m s 18432 (by decide) initial
  let p2 := CandidateScorePosition.evaluate m 48 s1
  let s2 := p2.val
  have r2 := pin
    (show Trace (model m) limits (CandidateScorePosition.code 48).surfaceBody s1 s2 from
      ⟨p2.property, CandidateScorePosition.safe m 48 s1 limits (by decide) (by decide +kernel)⟩)
    (CandidateScorePosition.source shifted)
  have w2 := CandidateScorePosition.words m 48 s1 (by decide)
  let p3 := CandidateScoreRelative.evaluate m 48 s2
  let s3 := p3.val
  have r3 := pin
    (show Trace (model m) limits (CandidateScoreRelative.code 48).surfaceBody s2 s3 from
      ⟨p3.property, CandidateScoreRelative.safe m 48 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreRelative.source shifted)
  have w3 := CandidateScoreRelative.words m 48 s2 (by decide) w2
  let p4 := CandidateScorePredicate.evaluate m 2304 s3
  let s4 := p4.val
  have r4 := pin
    (show Trace (model m) limits (CandidateScorePredicate.code 2304).surfaceBody s3 s4 from
      ⟨p4.property, CandidateScorePredicate.safe m 2304 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScorePredicate.source shifted)
  have w4 := CandidateScorePredicate.words m 2304 s3 (by decide) w3
  let p5 := CandidateScoreMask.evaluate m 18432 s4
  let s5 := p5.val
  have r5 := pin
    (show Trace (model m) limits (CandidateScoreMask.code 18432).surfaceBody s4 s5 from
      ⟨p5.property, CandidateScoreMask.safe m 18432 s4 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreMask.source shifted)
  have readyScore := keep_score (r2.concat (r3.concat r4)) (by cases shifted <;> decide +kernel) w1
  have w5 := CandidateFirstRow.mask m s4 18432 (by decide) w4 readyScore
  let p6 := CandidateScoreSoftmax.evaluate m 18432 s5
  let s6 := p6.val
  have r6 := pin
    (show Trace (model m) limits (CandidateScoreSoftmax.code 18432).surfaceBody s5 s6 from
      ⟨p6.property, CandidateScoreSoftmax.safe m 18432 s5 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreSoftmax.source shifted)
  have w6 := CandidateFirstRow.softmax rest s5 18432 (by decide) w5
  let p7 := CandidateScoreCast.evaluate m 18432 s6
  let s7 := p7.val
  have r7 := pin
    (show Trace (model m) limits (CandidateScoreCast.code 18432).surfaceBody s6 s7 from
      ⟨p7.property, CandidateScoreCast.safe m 18432 s6 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreCast.source shifted)
  have w7 := CandidateFirstRow.narrow m 18432 s6 (by decide) w6
  have prepared := r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7)))))
  exact ⟨s7, pin prepared (probability_partition shifted), w7⟩

attribute [local irreducible] SourceLayout.candidateBody CandidateScoreAdd.evaluate in
theorem execute (rest : Algebra Word) (shifted : Bool) (s : State Word)
    (rotary : First s "candidate_vbmm_3" (fp zero32))
    (latent : MemoryAs s "candidate_vmm_3" 18432 (fun _ => fp scoreWord))
    (values : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (model (witnessRest rest)) limits ((body shifted).drop 347 |>.take 51) s t ∧
      FirstCandidateValues.FirstValueRows t := by
  let m := witnessRest rest
  let p0 := CandidateScoreAdd.evaluate m 18432 s
  let s0 := p0.val
  have r0 := pin
    (show Trace (model m) limits (CandidateScoreAdd.code 18432).surfaceBody s s0 from
      ⟨p0.property, CandidateScoreAdd.safe m 18432 s limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreAdd.source shifted)
  have scores := CandidateFirstRow.add m s 18432 (by decide) rotary latent
  obtain ⟨b, ran, weights⟩ := probabilities rest shifted s0 scores
  obtain ⟨t, dot, observed, _⟩ := FirstCandidateValues.execute m shifted limits b weights
    (keep (r0.concat ran) (by cases shifted <;> decide +kernel) values) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact ⟨t, pin (r0.concat (ran.concat dot)) (partition shifted), observed⟩

#axiomsClean keep_score
#axiomsClean probability_partition
#axiomsClean partition
#axiomsClean probabilities
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateFirstAttention
