import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateWideScoreRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ScoreMask.Fill
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateSegmentLogits

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp scoreWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateScoreWiden (Segment width offset Widened)
open PackedWords (ScoreWords)
open CandidateWideScore (area)
open ScoreMask

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

private theorem keep_pack {M : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {r : RegionName} {query : Bool} (trace : Trace M limits c s t)
    (readonly : c.all (avoids r) = Bool.true) (data : ScoreWords s r query) :
    ScoreWords t r query := by
  intro i live
  obtain ⟨v, value, head⟩ := data i live
  exact ⟨v, (preserved M r i c readonly s t trace.ran).trans value, head⟩

private theorem keep_wide {M : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {seg : Segment} {query : Bool} (trace : Trace M limits c s t)
    (readonly : c.all (avoids (CandidateScoreWiden.dest seg query)) = Bool.true)
    (data : Widened s seg query) : Widened t seg query := by
  intro i live
  obtain ⟨v, value, head⟩ := data i live
  exact ⟨v, (preserved M _ i c readonly s t trace.ran).trans value, head⟩

abbrev Chunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg)).take 36

def Logits (seg : Segment) (s : State Word) : Prop :=
  MemoryAs s (Fill.target seg) (8 * area seg)
    (fun i => fp (SegmentRowWords.logit (i / width seg % width seg) (i % width seg)))

abbrev WidenChunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg)).take 10

abbrev ScoreChunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 10)).take 26

abbrev MaskChunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 14)).take 22

private theorem widen_layout (seg : Segment) :
    CandidateScoreWiden.chunk seg Bool.true ++ CandidateScoreWiden.chunk seg Bool.false = WidenChunk seg := by
  cases seg <;> rfl

private theorem mask_layout (seg : Segment) :
    Scale.chunk seg ++ (Position.chunk seg ++ (Relative.chunk seg ++
      (Predicate.chunk seg ++ Fill.chunk seg))) = MaskChunk seg := by
  cases seg <;> rfl

private theorem score_layout (seg : Segment) :
    CandidateWideScore.chunk seg ++ MaskChunk seg = ScoreChunk seg := by
  cases seg <;> rfl

private theorem layout (seg : Segment) : WidenChunk seg ++ ScoreChunk seg = Chunk seg := by
  cases seg <;> rfl

attribute [local irreducible] local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem widen (rest : Algebra Word) (seg : Segment) (s : State Word)
    (query : ScoreWords s "candidate_vcat_6" Bool.true)
    (key : ScoreWords s "candidate_vcat_7" Bool.false) :
    ∃ t, Trace (backend rest) limits (WidenChunk seg) s t ∧
      Widened t seg Bool.true ∧ Widened t seg Bool.false := by
  obtain ⟨a, runQ, widenedQ⟩ := CandidateScoreWiden.execute rest seg Bool.true s query
  obtain ⟨t, runK, widenedK⟩ := CandidateScoreWiden.execute rest seg Bool.false a
    (keep_pack runQ (by cases seg <;> decide +kernel) key)
  exact ⟨t, pin (runQ.concat runK) (widen_layout seg),
    keep_wide runK (by cases seg <;> decide +kernel) widenedQ, widenedK⟩

attribute [local irreducible] local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem mask (rest : Algebra Word) (seg : Segment) (s : State Word)
    (scores : MemoryAs s (CandidateWideScore.result seg) (8 * area seg) (fun _ => fp scoreWord)) :
    ∃ t, Trace (backend rest) limits (MaskChunk seg) s t ∧ Logits seg t := by
  obtain ⟨d, scale, scaled⟩ := Scale.execute rest seg s scores
  obtain ⟨e, position, pos⟩ := Position.execute rest seg d
  obtain ⟨f, relative, rel⟩ := Relative.execute rest seg e pos
  obtain ⟨g, pred, flag⟩ := Predicate.execute rest seg f rel
  have ready := keep (position.concat (relative.concat pred)) (by cases seg <;> decide +kernel) scaled
  obtain ⟨t, fill, masked⟩ := Fill.execute rest seg g flag ready
  exact ⟨t, pin (scale.concat (position.concat (relative.concat (pred.concat fill)))) (mask_layout seg), masked⟩

attribute [local irreducible] local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem score (rest : Algebra Word) (seg : Segment) (s : State Word)
    (query : Widened s seg Bool.true) (key : Widened s seg Bool.false) :
    ∃ t, Trace (backend rest) limits (ScoreChunk seg) s t ∧ Logits seg t := by
  obtain ⟨a, dot, scores⟩ := CandidateWideScoreRun.execute rest seg s query key
  obtain ⟨t, ran, logits⟩ := mask rest seg a scores
  exact ⟨t, pin (dot.concat ran) (score_layout seg), logits⟩

attribute [local irreducible] local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (query : ScoreWords s "candidate_vcat_6" Bool.true)
    (key : ScoreWords s "candidate_vcat_7" Bool.false) :
    ∃ t, Trace (backend rest) limits (Chunk seg) s t ∧ Logits seg t := by
  obtain ⟨a, pack, q, k⟩ := widen rest seg s query key
  obtain ⟨t, ran, logits⟩ := score rest seg a q k
  exact ⟨t, pin (pack.concat ran) (layout seg), logits⟩

#axiomsClean keep_pack
#axiomsClean keep_wide
#axiomsClean layout
#axiomsClean widen
#axiomsClean mask
#axiomsClean score
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateSegmentLogits
