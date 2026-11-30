import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ScoreNormalization.Narrow
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ProjectedHeads
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.SegmentProbabilities
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateScoreWiden (Segment Widened dest offset)
open ScoreNormalization
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 18000000
private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds
private abbrev body := local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody
abbrev chunk (seg : Segment) := (body.drop (offset seg)).take 52
structure Data (seg : Segment) (s : State Word) : Prop where
  probability : Softmax.Probabilities seg s
  weights : Narrow.Weights seg s
  query : Widened s seg Bool.true
  key : Widened s seg Bool.false

theorem keepWide {M : Algebra Word} {b : RegionName → Nat} {code : List ComputeStmt} {s t : State Word}
    {seg : Segment} {side : Bool} (run : Trace M b code s t) (free : code.all (avoids (dest seg side)) = Bool.true)
    (old : Widened s seg side) : Widened t seg side := by
  intro i hi
  obtain ⟨v, cell, fact⟩ := old i hi
  exact ⟨v, (preserved M _ i code free s t run.ran).trans cell, fact⟩

theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (qIn : PackedWords.ScoreWords s "candidate_vcat_6" Bool.true) (kIn : PackedWords.ScoreWords s "candidate_vcat_7" Bool.false) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Data seg t := by
  obtain ⟨a, widen, q, k⟩ := CandidateSegmentLogits.widen rest seg s qIn kIn
  obtain ⟨b, score, logits⟩ := CandidateSegmentLogits.score rest seg a q k
  obtain ⟨c, softmax, probability⟩ := Softmax.execute rest seg b logits
  obtain ⟨t, narrow, weights⟩ := Narrow.execute rest seg c probability
  have last := score.concat (softmax.concat narrow)
  exact ⟨t, pin (widen.concat last) (by cases seg <;> rfl),
    ⟨keep narrow (by cases seg <;> decide +kernel) probability, weights,
      keepWide last (by cases seg <;> decide +kernel) q, keepWide last (by cases seg <;> decide +kernel) k⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.SegmentProbabilities
