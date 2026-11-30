import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateForwardJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateEarlySetup
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateGradientJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.SegmentAdjoints

open local_mla_fa4_absorb_varlen_dx

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open CandidateScoreWiden (Segment backwardOffset)
open CandidateSegmentForward (keep_packed)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 22000000

private abbrev limits := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev body := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody

private abbrev segCode (seg : Segment) := (body.drop (backwardOffset seg)).take 123
abbrev chunk := (body.drop 346).take 595

private theorem segment_layout (seg : Segment) :
    CandidateBackwardReplay.chunk seg ++ CandidateSegmentGradient.chunk seg = segCode seg := by
  cases seg <;> rfl

private theorem layout :
    ((body.drop 346).take 201) ++ (((body.drop 547).take 10) ++
      (segCode .first ++ (segCode .middle ++ (segCode .last ++ CandidateGradientJoin.chunk)))) = chunk := rfl

private theorem keep_inputs {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    (ran : Trace A limits c s t) (input : CandidateBackwardReplay.Inputs s)
    (q : c.all (avoids "candidate_vcat_7") = Bool.true)
    (k : c.all (avoids "candidate_vcat_8") = Bool.true)
    (v : c.all (avoids "candidate_vbmm_6") = Bool.true)
    (u : c.all (avoids "candidate_vmm_10") = Bool.true)
    (o : c.all (avoids "candidate_vcat_9") = Bool.true)
    (l : c.all (avoids "candidate_vcat_10") = Bool.true) :
    CandidateBackwardReplay.Inputs t :=
  ⟨⟨keep_packed ran q input.query, keep_packed ran k input.key, keep ran v input.value,
      keep ran u input.upstream⟩, keep ran o input.outputWord, keep ran l input.lse⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
private theorem segment (rest : Algebra Word) (seg : Segment) (s : State Word)
    (inputs : CandidateBackwardReplay.Inputs s) :
    ∃ t, Trace (backend rest) limits (segCode seg) s t ∧ CandidateSegmentGradient.Result seg t := by
  obtain ⟨a, start, ready⟩ := CandidateBackwardReplay.execute rest seg s inputs
  obtain ⟨t, finish, result⟩ := CandidateSegmentGradient.execute rest seg a ready
  exact ⟨t, pin (start.concat finish) (segment_layout seg), result⟩

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (query : CandidateScorePack.ScoreWords s "candidate_vcat_7" Bool.true)
    (key : CandidateScorePack.ScoreWords s "candidate_vcat_8" Bool.false)
    (valuesInput : VeriTile.Triton.FP.NonAbsorbWideScore.MemoryAs s "candidate_vbmm_6" 131072
      (fun _ => VeriTile.Triton.FP.NonAbsorbWideScore.bf VeriTile.Triton.FP.PermutePair.plus16))
    (upstream : CandidateEarlySetup.Upstream s) :
    ∃ t, Trace (backend (withLog rest)) limits chunk s t ∧ CandidateGradientJoin.Joined t := by
  let M := withLog rest
  obtain ⟨a, forward, values⟩ := CandidateSegmentForward.execute rest s query key valuesInput
  obtain ⟨b, joinForward, output, lse⟩ := CandidateForwardJoin.execute M a values
  have front := forward.concat joinForward
  have start : CandidateBackwardReplay.Inputs b :=
    ⟨⟨keep_packed front (by decide +kernel) query, keep_packed front (by decide +kernel) key,
        keep front (by decide +kernel) valuesInput, keep front (by decide +kernel) upstream⟩, output, lse⟩
  obtain ⟨c, first, x⟩ := segment M .first b start
  have middleInput := keep_inputs first start (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, middle, y⟩ := segment M .middle c middleInput
  have lastInput := keep_inputs middle middleInput (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨e, last, z⟩ := segment M .last d lastInput
  have afterFirst := middle.concat last
  have xAtEnd : CandidateSegmentGradient.Result .first e :=
    ⟨keep afterFirst (by decide +kernel) x.query, keep afterFirst (by decide +kernel) x.key,
      keep afterFirst (by decide +kernel) x.value⟩
  have yAtEnd : CandidateSegmentGradient.Result .middle e :=
    ⟨keep last (by decide +kernel) y.query, keep last (by decide +kernel) y.key,
      keep last (by decide +kernel) y.value⟩
  obtain ⟨t, finish, output⟩ := CandidateGradientJoin.execute M e xAtEnd yAtEnd z
  exact ⟨t, pin (forward.concat (joinForward.concat (first.concat (middle.concat (last.concat finish))))) layout,
    output⟩

#axiomsClean segment_layout
#axiomsClean layout
#axiomsClean segment
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.SegmentAdjoints
