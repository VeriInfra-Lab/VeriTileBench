import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentValueRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ScoreNormalization.Log

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentForward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateScorePack (ScoreWords)
open CandidateScoreWiden (Segment offset)
open CandidateSegmentValueRun (ValuesZero Output)
open ScoreNormalization

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 15500000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev slice (begin length : Nat) := (body.drop begin).take length

abbrev chunk (seg : Segment) := slice (offset seg) 67

private theorem layout (seg : Segment) :
    CandidateSegmentLogits.Chunk seg ++ (Softmax.chunk seg ++ (Narrow.chunk seg ++
      (CandidateSegmentValue.chunk seg ++ Log.chunk seg))) = chunk seg := by
  cases seg <;> rfl

attribute [local irreducible] Kernels.candidate in
theorem phase (rest : Algebra Word) (seg : Segment) (s : State Word)
    (query : ScoreWords s "candidate_vcat_7" Bool.true)
    (key : ScoreWords s "candidate_vcat_8" Bool.false) (values : ValuesZero s) :
    ∃ t, Trace (backend (withLog rest)) limits (chunk seg) s t ∧ Output seg t ∧ Log.Logarithms seg t := by
  let base := withLog rest
  obtain ⟨a, score, logits⟩ := CandidateSegmentLogits.execute base seg s query key
  obtain ⟨b, normalize, probability⟩ := Softmax.execute base seg a logits
  obtain ⟨c, narrow, weights⟩ := Narrow.execute base seg b probability
  obtain ⟨d, product, output⟩ := CandidateSegmentValueRun.execute base seg c weights
    (keep (score.concat (normalize.concat narrow)) (by cases seg <;> decide +kernel) values)
  obtain ⟨t, log, normalizer⟩ := Log.execute rest seg d
    (keep (normalize.concat (narrow.concat product)) (by cases seg <;> decide +kernel) logits)
  exact ⟨t, pin (score.concat (normalize.concat (narrow.concat (product.concat log)))) (layout seg),
    keep log (by cases seg <;> decide +kernel) output, normalizer⟩

theorem keep_packed {M : Algebra Word} {s t : State Word} {c : List ComputeStmt}
    {r : RegionName} {query : Bool} (ran : Trace M limits c s t)
    (undeclared : c.all (avoids r) = Bool.true) (words : ScoreWords s r query) : ScoreWords t r query := by
  intro i live
  obtain ⟨w, word, lane⟩ := words i live
  exact ⟨w, (preserved M r i c undeclared s t ran.ran).trans word, lane⟩

structure Results (s : State Word) : Prop where
  firstOutput : Output .first s
  middleOutput : Output .middle s
  lastOutput : Output .last s
  firstNormalizer : Log.Logarithms .first s
  middleNormalizer : Log.Logarithms .middle s
  lastNormalizer : Log.Logarithms .last s

private theorem joined :
    chunk .first ++ (chunk .middle ++ chunk .last) = slice 346 201 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : ScoreWords s "candidate_vcat_7" Bool.true)
    (key : ScoreWords s "candidate_vcat_8" Bool.false) (values : ValuesZero s) :
    ∃ t, Trace (backend (withLog rest)) limits (slice 346 201) s t ∧ Results t := by
  obtain ⟨a, first, x, nx⟩ := phase rest .first s query key values
  have q := keep_packed first (by decide +kernel) query
  have k := keep_packed first (by decide +kernel) key
  have v := keep first (by decide +kernel) values
  obtain ⟨b, middle, y, ny⟩ := phase rest .middle a q k v
  obtain ⟨t, last, z, nz⟩ := phase rest .last b
    (keep_packed middle (by decide +kernel) q) (keep_packed middle (by decide +kernel) k)
    (keep middle (by decide +kernel) v)
  have afterFirst := middle.concat last
  exact ⟨t, pin (first.concat afterFirst) joined,
    ⟨keep afterFirst (by decide +kernel) x, keep last (by decide +kernel) y, z,
      keep afterFirst (by decide +kernel) nx, keep last (by decide +kernel) ny, nz⟩⟩

#axiomsClean phase
#axiomsClean keep_packed
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateSegmentForward
