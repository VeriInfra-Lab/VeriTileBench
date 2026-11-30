import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardOutputCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.JoinedNormalizers
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.CastFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.CastMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.CastLast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.BackwardFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.BackwardMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.BackwardLast

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedBackwardSegment

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment backwardOffset dest)
open CandidateTraceSource (names donorBody targetBody slice former limits)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 21000000

private def offset : Segment → Nat
  | .first => 646
  | .middle => 769
  | .last => 892

abbrev chunk (seg : Segment) := slice targetBody (offset seg) 123

abbrev Inputs (s : State Word) := CandidateBackwardReplay.StartInputs (relabel names.symm s)

abbrev Result (seg : Segment) (s : State Word) := CandidateSegmentGradient.Result seg (relabel names.symm s)

private theorem carry {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace A limits c s t) (frame : c.all (avoids (names.regions r)) = Bool.true)
    (data : MemoryAs (relabel names.symm s) r n v) :
    MemoryAs (relabel names.symm t) r n v :=
  fun i live => (preserved A (names.regions r) i c frame s t ran.ran).trans (data i live)

private theorem carry_heads {A : Algebra Word} {c : List ComputeStmt} {s t : State Word}
    {seg : Segment} {query : Bool} (ran : Trace A limits c s t)
    (frame : c.all (avoids (names.regions ((CandidateBackwardScoreSource.names seg).regions (dest seg query)))) =
      Bool.true)
    (data : CandidateBackwardReplay.WidenedAt seg query (relabel names.symm s)) :
    CandidateBackwardReplay.WidenedAt seg query (relabel names.symm t) := by
  intro i live
  obtain ⟨w, value, channel⟩ := data i live
  exact ⟨w, (preserved A _ i c frame s t ran.ran).trans value, channel⟩

private theorem base_layout (seg : Segment) :
    CandidateBackwardReplay.scoreChunk seg ++ CandidateSegmentGradient.chunk seg =
      slice donorBody (backwardOffset seg + 25) 98 := by
  cases seg <;> rfl

private theorem layout (seg : Segment) :
    slice targetBody (offset seg) 20 ++ (ForwardOutputCasts.chunk seg ++
      slice targetBody (offset seg + 25) 98) = chunk seg := by
  cases seg <;> rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (info : Inputs s) (logs : JoinedNormalizers.Joined s) (outputs : ForwardOutputCasts.InputZero s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Result seg t := by
  let A := backend rest
  obtain ⟨u, opening, started⟩ := CandidateBackwardReplay.start rest seg (relabel names.symm s) info
  let a := relabel names u
  have first : Trace A limits (slice targetBody (offset seg) 20) s a := by
    cases seg
    · exact CandidateTraceSource.CastFirst.transport A s u opening
    · exact CandidateTraceSource.CastMiddle.transport A s u opening
    · exact CandidateTraceSource.CastLast.transport A s u opening
  have inverse : relabel names.symm a = u := relabel_inverse names.symm u
  have atA : CandidateBackwardReplay.Started seg (relabel names.symm a) := inverse.symm ▸ started
  obtain ⟨b, cast, out⟩ := ForwardOutputCasts.execute rest seg a (keep first (by cases seg <;> decide +kernel) outputs)
  have ready : CandidateBackwardReplay.BeforeScore seg (relabel names.symm b) := ⟨
    ⟨carry_heads cast (by cases seg <;> decide +kernel) atA.query,
      carry_heads cast (by cases seg <;> decide +kernel) atA.key,
      carry cast (by cases seg <;> decide +kernel) atA.value,
      carry cast (by cases seg <;> decide +kernel) atA.upstream⟩,
    source_memory (names := names) (by cases seg <;> rfl) out,
    carry (first.concat cast) (by cases seg <;> decide +kernel) logs⟩
  obtain ⟨v, scores, operands⟩ := CandidateBackwardReplay.scores rest seg (relabel names.symm b) ready
  obtain ⟨t, gradients, words⟩ := CandidateSegmentGradient.execute rest seg v operands
  have actual := pin (scores.concat gradients) (base_layout seg)
  have last : Trace A limits (slice targetBody (offset seg + 25) 98) b (relabel names t) := by
    cases seg
    · exact CandidateTraceSource.BackwardFirst.transport A b t actual
    · exact CandidateTraceSource.BackwardMiddle.transport A b t actual
    · exact CandidateTraceSource.BackwardLast.transport A b t actual
  refine ⟨relabel names t, pin (first.concat (cast.concat last)) (layout seg), ?_⟩
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  change CandidateSegmentGradient.Result seg (relabel names.symm (relabel names t))
  rw [inverse]
  exact words

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.ReusedBackwardSegment
