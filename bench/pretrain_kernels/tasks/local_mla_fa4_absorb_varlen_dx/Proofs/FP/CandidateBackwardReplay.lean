import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateBackwardScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BackwardExponentExponent

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateBackwardReplay

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open CandidateScoreWiden (Segment Widened dest)
open CandidateScorePack (ScoreWords)
open CandidateBackwardZeroCasts (InputZero OutputZero offset)
open CandidateBackwardScoreSource (names)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15500000

private abbrev limits := BufferBounds.bounds
private abbrev body := Kernels.candidate.surfaceBody

def WidenedAt (seg : Segment) (query : Bool) (s : State Word) : Prop :=
  Widened (relabel (names seg).symm s) seg query

structure StartInputs (s : State Word) : Prop where
  query : ScoreWords s "candidate_vcat_7" Bool.true
  key : ScoreWords s "candidate_vcat_8" Bool.false
  value : InputZero .value s
  upstream : InputZero .upstream s

structure Inputs (s : State Word) extends StartInputs s where
  outputWord : InputZero .forwardOutput s
  lse : BackwardExponentShift.SavedNormalizers s

structure Ready (seg : Segment) (s : State Word) : Prop where
  query : WidenedAt seg Bool.true s
  key : WidenedAt seg Bool.false s
  value : OutputZero seg .value s
  upstream : OutputZero seg .upstream s
  outputWord : OutputZero seg .forwardOutput s
  exponent : BackwardExponentExponent.Output seg s

theorem keep_widen {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {seg : Segment} {query : Bool} (ran : Trace A limits c s t)
    (frame : c.all (avoids ((names seg).regions (dest seg query))) = Bool.true)
    (input : WidenedAt seg query s) : WidenedAt seg query t := by
  intro i live
  obtain ⟨v, observed, coordinate⟩ := input i live
  refine ⟨v, ?_, coordinate⟩
  exact (preserved A ((names seg).regions (dest seg query)) i c frame s t ran.ran).trans observed

private theorem packed_at_source {s : State Word} {r : RegionName} {query : Bool} (seg : Segment)
    (same : (names seg).regions r = r) (raw : ScoreWords s r query) :
    ScoreWords (relabel (names seg).symm s) r query := by
  intro i live
  obtain ⟨v, word, head⟩ := raw i live
  refine ⟨v, ?_, head⟩
  change s.mem ((names seg).regions r) i = _
  rw [same]
  exact word

private theorem adjust_widen {seg : Segment} {query : Bool} {s : State Word}
    (cell : Widened s seg query) : WidenedAt seg query (relabel (names seg) s) := by
  have inverse : relabel (names seg).symm (relabel (names seg) s) = s :=
    relabel_inverse (names seg).symm s
  unfold WidenedAt
  rw [inverse]
  exact cell

abbrev chunk (seg : Segment) := (body.drop (offset seg)).take 61

abbrev startChunk (seg : Segment) := (body.drop (offset seg)).take 20

abbrev scoreChunk (seg : Segment) := (body.drop (offset seg + 25)).take 36

structure Started (seg : Segment) (s : State Word) : Prop where
  query : WidenedAt seg Bool.true s
  key : WidenedAt seg Bool.false s
  value : OutputZero seg .value s
  upstream : OutputZero seg .upstream s

structure BeforeScore (seg : Segment) (s : State Word) extends Started seg s where
  outputWord : OutputZero seg .forwardOutput s
  lse : BackwardExponentShift.SavedNormalizers s

private theorem start_layout (seg : Segment) :
    CandidateBackwardScoreSource.WidenChunk seg ++ (CandidateBackwardZeroCasts.chunk seg .value ++
      CandidateBackwardZeroCasts.chunk seg .upstream) = startChunk seg := by
  cases seg <;> rfl

private theorem score_layout (seg : Segment) :
    CandidateBackwardScoreSource.ScoreChunk seg ++ (BackwardExponentShift.chunk seg ++
      BackwardExponentExponent.chunk seg) = scoreChunk seg := by
  cases seg <;> rfl

private theorem layout (seg : Segment) :
    startChunk seg ++ (CandidateBackwardZeroCasts.chunk seg .forwardOutput ++ scoreChunk seg) = chunk seg := by
  cases seg <;> rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem start (rest : Algebra Word) (seg : Segment) (s : State Word) (data : StartInputs s) :
    ∃ t, Trace (backend rest) limits (startChunk seg) s t ∧ Started seg t := by
  let A := backend rest
  let map := names seg
  obtain ⟨p, prep, q, k⟩ := CandidateSegmentLogits.widen rest seg (relabel map.symm s)
    (packed_at_source seg (by cases seg <;> decide +kernel) data.query)
    (packed_at_source seg (by cases seg <;> decide +kernel) data.key)
  let a := relabel map p
  have widen := CandidateBackwardScoreSource.widen A seg s p prep
  obtain ⟨b, castV, v⟩ := CandidateBackwardZeroCasts.execute rest seg .value a
    (keep widen (by cases seg <;> decide +kernel) data.value)
  obtain ⟨t, castG, g⟩ := CandidateBackwardZeroCasts.execute rest seg .upstream b
    (keep (widen.concat castV) (by cases seg <;> decide +kernel) data.upstream)
  have casts := castV.concat castG
  exact ⟨t, pin (widen.concat casts) (start_layout seg),
    ⟨keep_widen casts (by cases seg <;> decide +kernel) (adjust_widen q),
      keep_widen casts (by cases seg <;> decide +kernel) (adjust_widen k),
      keep castG (by cases seg <;> decide +kernel) v, g⟩⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem scores (rest : Algebra Word) (seg : Segment) (s : State Word) (data : BeforeScore seg s) :
    ∃ t, Trace (backend rest) limits (scoreChunk seg) s t ∧ Ready seg t := by
  let A := backend rest
  let map := names seg
  obtain ⟨u, raw, rawLogits⟩ := CandidateSegmentLogits.score rest seg (relabel map.symm s) data.query data.key
  let a := relabel map u
  have score := CandidateBackwardScoreSource.score A seg s u raw
  have logits : BackwardExponentShift.Scores seg a :=
    target_memory (names := map) (by cases seg <;> decide +kernel) rawLogits
  obtain ⟨f, shift, shifted⟩ := BackwardExponentShift.execute rest seg a logits
    (keep score (by cases seg <;> decide +kernel) data.lse)
  obtain ⟨t, exp, exponents⟩ := BackwardExponentExponent.execute rest seg f shifted
  have ran := score.concat (shift.concat exp)
  exact ⟨t, pin ran (score_layout seg),
    ⟨keep_widen ran (by cases seg <;> decide +kernel) data.query,
      keep_widen ran (by cases seg <;> decide +kernel) data.key,
      keep ran (by cases seg <;> decide +kernel) data.value,
      keep ran (by cases seg <;> decide +kernel) data.upstream,
      keep ran (by cases seg <;> decide +kernel) data.outputWord, exponents⟩⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : Inputs s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Ready seg t := by
  obtain ⟨a, opening, started⟩ := start rest seg s data.toStartInputs
  obtain ⟨b, castOut, output⟩ := CandidateBackwardZeroCasts.execute rest seg .forwardOutput a
    (keep opening (by cases seg <;> decide +kernel) data.outputWord)
  have before : BeforeScore seg b := ⟨
    ⟨keep_widen castOut (by cases seg <;> decide +kernel) started.query,
      keep_widen castOut (by cases seg <;> decide +kernel) started.key,
      keep castOut (by cases seg <;> decide +kernel) started.value,
      keep castOut (by cases seg <;> decide +kernel) started.upstream⟩,
    output, keep (opening.concat castOut) (by cases seg <;> decide +kernel) data.lse⟩
  obtain ⟨t, score, ready⟩ := scores rest seg b before
  exact ⟨t, pin (opening.concat (castOut.concat score)) (layout seg), ready⟩

#axiomsClean keep_widen
#axiomsClean packed_at_source
#axiomsClean start
#axiomsClean scores
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateBackwardReplay
