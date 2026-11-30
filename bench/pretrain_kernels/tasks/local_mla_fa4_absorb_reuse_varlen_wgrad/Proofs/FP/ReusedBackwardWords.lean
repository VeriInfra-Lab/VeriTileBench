import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BackwardWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardOutputCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.JoinedNormalizers
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.CastFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.CastMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.CastLast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.BackwardFirst
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.BackwardMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.BackwardLast

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardWords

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
open local_mla_fa4_absorb_reuse_varlen_dx
open local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource (names donorBody targetBody slice former limits)
open local_mla_fa4_absorb_varlen_wgrad
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 21000000

def offset : Segment → Nat
  | .first => 646
  | .middle => 769
  | .last => 892

abbrev beforeKey (seg : Segment) := slice targetBody (offset seg) 86

abbrev keyValue (seg : Segment) := slice targetBody (offset seg + 100) 23

abbrev Inputs (s : State Word) := CandidateBackwardReplay.StartInputs (relabel names.symm s)

abbrev KeyResult (seg : Segment) (s : State Word) := GradientPoint.NarrowKey.Output seg (relabel names.symm s)

abbrev ValueResult (seg : Segment) (s : State Word) := GradientPoint.NarrowValue.Output seg (relabel names.symm s)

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

private theorem take_map {mappingName : Renaming} {a b : List ComputeStmt}
    (h : ProgramCorrespondence mappingName a b) (n : Nat) :
    ProgramCorrespondence mappingName (a.take n) (b.take n) := by
  induction h generalizing n with
  | empty => cases n <;> exact .empty
  | cons first _ ih =>
    cases n with
    | zero => exact .empty
    | succ k => exact .cons first (ih k)

private theorem drop_map {mappingName : Renaming} {a b : List ComputeStmt}
    (h : ProgramCorrespondence mappingName a b) (n : Nat) :
    ProgramCorrespondence mappingName (a.drop n) (b.drop n) := by
  induction h generalizing n with
  | empty => cases n <;> exact .empty
  | cons first rest ih =>
    cases n with
    | zero => exact .cons first rest
    | succ k => exact ih k

private theorem take_bounds {M : Algebra Word} {a b : RegionName → Nat} {c : List ComputeStmt}
    (safe : Transfers M a b c) (n : Nat) : Transfers M a b (c.take n) :=
  fun stmt listed => safe stmt ((List.take_sublist n c).subset listed)

private theorem drop_bounds {M : Algebra Word} {a b : RegionName → Nat} {c : List ComputeStmt}
    (safe : Transfers M a b c) (n : Nat) : Transfers M a b (c.drop n) :=
  fun stmt listed => safe stmt ((List.drop_sublist n c).subset listed)

private theorem mapping (seg : Segment) :
    ProgramCorrespondence names (slice donorBody (backwardOffset seg + 25) 98)
      (slice targetBody (offset seg + 25) 98) := by
  cases seg
  · exact CandidateTraceSource.BackwardFirst.correspondence
  · exact CandidateTraceSource.BackwardMiddle.correspondence
  · exact CandidateTraceSource.BackwardLast.correspondence

private theorem capacity (A : Algebra Word) (seg : Segment) :
    Transfers A former (sourceBounds names limits) (slice donorBody (backwardOffset seg + 25) 98) := by
  cases seg
  · exact CandidateTraceSource.BackwardFirst.bounded A
  · exact CandidateTraceSource.BackwardMiddle.bounded A
  · exact CandidateTraceSource.BackwardLast.bounded A

private theorem base_layout (seg : Segment) :
    CandidateBackwardReplay.scoreChunk seg ++ BackwardWords.derivative seg =
      (slice donorBody (backwardOffset seg + 25) 98).take 61 := by
  cases seg <;> rfl

private theorem source_dots (seg : Segment) :
    BackwardWords.keyValue seg = (slice donorBody (backwardOffset seg + 25) 98).drop 75 := by
  cases seg <;> rfl

private theorem target_dots (seg : Segment) :
    (slice targetBody (offset seg + 25) 98).drop 75 = keyValue seg := by
  cases seg <;> rfl

private theorem layout (seg : Segment) :
    slice targetBody (offset seg) 20 ++ (ForwardOutputCasts.chunk seg ++
      (slice targetBody (offset seg + 25) 98).take 61) = beforeKey seg := by
  cases seg <;> rfl

attribute [local irreducible] relabel local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (info : Inputs s) (logs : JoinedNormalizers.Joined s) (outputs : ForwardOutputCasts.InputZero s) :
    ∃ e t, Trace (backend rest) limits (beforeKey seg) s e ∧
      Trace (backend rest) limits (keyValue seg) e t ∧ KeyResult seg t ∧ ValueResult seg t := by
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
  obtain ⟨h, t, derivative, dots, key, value⟩ := BackwardWords.ofReady rest seg v operands
  have before := pin (scores.concat derivative) (base_layout seg)
  have beforeRun := (take_map (mapping seg) 61).transfer_trace A limits b h before.ran
    (trace A former (sourceBounds names limits) _ (take_bounds (capacity A seg) 61) _ before.safe)
  let e := relabel names h
  have dotsSource := pin dots (source_dots seg)
  have realigned : Trace A former ((slice donorBody (backwardOffset seg + 25) 98).drop 75)
      (relabel names.symm e) t := (relabel_inverse names.symm h).symm ▸ dotsSource
  have dotRun := (drop_map (mapping seg) 75).transfer_trace A limits e t realigned.ran
    (trace A former (sourceBounds names limits) _ (drop_bounds (capacity A seg) 75) _ realigned.safe)
  refine ⟨e, relabel names t, pin (first.concat (cast.concat beforeRun)) (layout seg),
    pin dotRun (target_dots seg), ?_⟩
  have inverse : relabel names.symm (relabel names t) = t := relabel_inverse names.symm t
  change GradientPoint.NarrowKey.Output seg (relabel names.symm (relabel names t)) ∧
    GradientPoint.NarrowValue.Output seg (relabel names.symm (relabel names t))
  rw [inverse]
  exact ⟨key, value⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedBackwardWords
