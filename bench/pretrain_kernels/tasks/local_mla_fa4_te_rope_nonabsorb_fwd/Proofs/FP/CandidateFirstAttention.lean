import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateFirstRow
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateScorePosition
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateScoreRelative

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateFirstAttention

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest model scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateFirstRow (First)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000

private abbrev limits := BufferBounds.bounds
private abbrev body := SourceLayout.candidate

private theorem keep_score {M : Algebra Word} {s t : State Word} {region : RegionName}
    {word : Cell Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t) (readonly : code.all (avoids region) = Bool.true)
    (data : First s region word) : First t region word :=
  fun g => (preserved M region (g.val * 16384) code readonly s t ran.ran).trans (data g)

private theorem probability_partition :
    (body.drop 333).take 5 ++ ((body.drop 338).take 4 ++ ((body.drop 342).take 4 ++ ((body.drop 346).take 4 ++ ((body.drop 350).take 5 ++ ((body.drop 355).take 11 ++ ((body.drop 366).take 5)))))) =
      (body.drop 333).take 38 := by
  rfl

attribute [local irreducible] Kernels.candidate
  CandidateScoreScale.evaluate CandidateScorePosition.evaluate CandidateScoreRelative.evaluate
  CandidateScorePredicate.evaluate CandidateScoreMask.evaluate CandidateScoreSoftmax.evaluate
  CandidateScoreCast.evaluate in
theorem probabilities (rest : Algebra Word) (s : State Word)
    (initial : First s "candidate_vbmm_4" (fp scoreWord)) :
    ∃ t, Trace (model (witnessRest rest)) limits (body.drop 333 |>.take 38) s t ∧
      CandidateFirstRow.FirstRow t "candidate_vto_copy_30" 8 (fun j => bf (CandidateFirstRow.weight16 j)) := by
  let m := witnessRest rest
  let p1 := CandidateScoreScale.evaluate m 131072 s
  let s1 := p1.val
  have r1 := pin
    (show Trace (model m) limits (CandidateScoreScale.code 131072).surfaceBody s s1 from
      ⟨p1.property, CandidateScoreScale.safe m 131072 s limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreScale.source)
  have w1 := CandidateFirstRow.scale m s 131072 (by decide) initial
  let p2 := CandidateScorePosition.evaluate m 128 s1
  let s2 := p2.val
  have r2 := pin
    (show Trace (model m) limits (CandidateScorePosition.code 128).surfaceBody s1 s2 from
      ⟨p2.property, CandidateScorePosition.safe m 128 s1 limits (by decide) (by decide +kernel)⟩)
    (CandidateScorePosition.source)
  have w2 := CandidateScorePosition.words m 128 s1 (by decide)
  let p3 := CandidateScoreRelative.evaluate m 128 s2
  let s3 := p3.val
  have r3 := pin
    (show Trace (model m) limits (CandidateScoreRelative.code 128).surfaceBody s2 s3 from
      ⟨p3.property, CandidateScoreRelative.safe m 128 s2 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreRelative.source)
  have w3 := CandidateScoreRelative.words m 128 s2 (by decide) w2
  let p4 := CandidateScorePredicate.evaluate m 16384 s3
  let s4 := p4.val
  have r4 := pin
    (show Trace (model m) limits (CandidateScorePredicate.code 16384).surfaceBody s3 s4 from
      ⟨p4.property, CandidateScorePredicate.safe m 16384 s3 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScorePredicate.source)
  have w4 := CandidateScorePredicate.words m 16384 s3 (by decide) w3
  let p5 := CandidateScoreMask.evaluate m 131072 s4
  let s5 := p5.val
  have r5 := pin
    (show Trace (model m) limits (CandidateScoreMask.code 131072).surfaceBody s4 s5 from
      ⟨p5.property, CandidateScoreMask.safe m 131072 s4 limits (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreMask.source)
  have readyScore := keep_score (r2.concat (r3.concat r4)) (by decide +kernel) w1
  have w5 := CandidateFirstRow.mask m s4 131072 (by decide) w4 readyScore
  let p6 := CandidateScoreSoftmax.evaluate m 131072 s5
  let s6 := p6.val
  have r6 := pin
    (show Trace (model m) limits (CandidateScoreSoftmax.code 131072).surfaceBody s5 s6 from
      ⟨p6.property, CandidateScoreSoftmax.safe m 131072 s5 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreSoftmax.source)
  have w6 := CandidateFirstRow.softmax rest s5 131072 (by decide) w5
  let p7 := CandidateScoreCast.evaluate m 131072 s6
  let s7 := p7.val
  have r7 := pin
    (show Trace (model m) limits (CandidateScoreCast.code 131072).surfaceBody s6 s7 from
      ⟨p7.property, CandidateScoreCast.safe m 131072 s6 limits (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (CandidateScoreCast.source)
  have w7 := CandidateFirstRow.narrow m 131072 s6 (by decide) w6
  have prepared := r1.concat (r2.concat (r3.concat (r4.concat (r5.concat (r6.concat r7)))))
  exact ⟨s7, pin prepared probability_partition, w7⟩

#axiomsClean keep_score
#axiomsClean probability_partition
#axiomsClean probabilities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.CandidateFirstAttention
