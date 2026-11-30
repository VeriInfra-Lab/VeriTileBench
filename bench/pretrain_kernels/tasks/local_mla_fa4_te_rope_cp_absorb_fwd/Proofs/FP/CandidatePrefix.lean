import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ValueRankSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ValueCutSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.SortPublish
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.IndexRankSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.IndexCutSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.TokenReorder
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ProjectionSource (body machine)
open ReferenceSource (slice limits)
open BuildPositions (unshiftedAt)
open SortPublish (sortedValues sortedIndices)
open Positions (width inverse)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers

theorem next {M : Algebra Word} {b : RegionName → Nat} {code : List ComputeStmt} {s t u : State Word}
    (start len span : Nat) (head : Trace M b (slice code start len) s t)
    (tail : Trace M b (slice code (start + len) span) t u) :
    Trace M b (slice code start (len + span)) s u := by
  apply pin (head.concat tail)
  rw [slice, slice, slice, List.take_add, List.drop_drop]

theorem keep {M : Algebra Word} {b : RegionName → Nat} {code : List ComputeStmt}
    {s t : State Word} {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M b code s t) (readOnly : code.all (avoids r) = Bool.true) (before : MemoryAs s r n f) :
    MemoryAs t r n f :=
  fun i hi => (preserved M r i code readOnly s t ran.ran).trans (before i hi)

private theorem sort_capacity (reuse : Bool) (r : RegionName)
    (member : r ∈ [RankLoop.dataBuffer, SortPublish.values, SortPublish.indices]) :
    RankLoop.caps r = limits reuse r := by
  rcases List.mem_cons.mp member with h | member
  · subst r
    cases reuse <;> decide +kernel
  rcases List.mem_cons.mp member with h | member
  · subst r
    cases reuse <;> decide +kernel
  have last : r = SortPublish.indices := List.mem_singleton.mp member
  subst r
  cases reuse <;> decide +kernel

private theorem capacity88 (reuse : Bool) (M : Algebra Word) :
    Transfers M RankLoop.caps (limits reuse) (slice Kernels.candidate.surfaceBody 88 5) := by
  have capacityAt := sort_capacity reuse
  prove_bound_transfer capacityAt

private theorem move88 (reuse : Bool) {M : Algebra Word} {s t : State Word}
    (ran : Trace M RankLoop.caps (slice Kernels.candidate.surfaceBody 88 5) s t) :
    Trace M (limits reuse) (slice (body reuse) 88 5) s t := by
  have known : slice Kernels.candidate.surfaceBody 88 5 = slice (body reuse) 88 5 := by
    cases reuse <;> rfl
  exact pin ⟨ran.ran, trace _ _ _ _ (capacity88 reuse _) _ ran.safe⟩ known

private theorem capacity93 (reuse : Bool) (M : Algebra Word) :
    Transfers M RankLoop.caps (limits reuse) (slice Kernels.candidate.surfaceBody 93 3) := by
  have capacityAt := sort_capacity reuse
  prove_bound_transfer capacityAt

private theorem move93 (reuse : Bool) {M : Algebra Word} {s t : State Word}
    (ran : Trace M RankLoop.caps (slice Kernels.candidate.surfaceBody 93 3) s t) :
    Trace M (limits reuse) (slice (body reuse) 93 3) s t := by
  have known : slice Kernels.candidate.surfaceBody 93 3 = slice (body reuse) 93 3 := by
    cases reuse <;> rfl
  exact pin ⟨ran.ran, trace _ _ _ _ (capacity93 reuse _) _ ran.safe⟩ known

private theorem capacity96 (reuse : Bool) (M : Algebra Word) :
    Transfers M RankLoop.caps (limits reuse) (slice Kernels.candidate.surfaceBody 96 3) := by
  have capacityAt := sort_capacity reuse
  prove_bound_transfer capacityAt

private theorem move96 (reuse : Bool) {M : Algebra Word} {s t : State Word}
    (ran : Trace M RankLoop.caps (slice Kernels.candidate.surfaceBody 96 3) s t) :
    Trace M (limits reuse) (slice (body reuse) 96 3) s t := by
  have known : slice Kernels.candidate.surfaceBody 96 3 = slice (body reuse) 96 3 := by
    cases reuse <;> rfl
  exact pin ⟨ran.ran, trace _ _ _ _ (capacity96 reuse _) _ ran.safe⟩ known

private theorem capacity99 (reuse : Bool) (M : Algebra Word) :
    Transfers M RankLoop.caps (limits reuse) (slice Kernels.candidate.surfaceBody 99 5) := by
  have capacityAt := sort_capacity reuse
  prove_bound_transfer capacityAt

private theorem move99 (reuse : Bool) {M : Algebra Word} {s t : State Word}
    (ran : Trace M RankLoop.caps (slice Kernels.candidate.surfaceBody 99 5) s t) :
    Trace M (limits reuse) (slice (body reuse) 99 5) s t := by
  have known : slice Kernels.candidate.surfaceBody 99 5 = slice (body reuse) 99 5 := by
    cases reuse <;> rfl
  exact pin ⟨ran.ran, trace _ _ _ _ (capacity99 reuse _) _ ran.safe⟩ known

private theorem capacity104 (reuse : Bool) (M : Algebra Word) :
    Transfers M RankLoop.caps (limits reuse) (slice Kernels.candidate.surfaceBody 104 3) := by
  have capacityAt := sort_capacity reuse
  prove_bound_transfer capacityAt

private theorem move104 (reuse : Bool) {M : Algebra Word} {s t : State Word}
    (ran : Trace M RankLoop.caps (slice Kernels.candidate.surfaceBody 104 3) s t) :
    Trace M (limits reuse) (slice (body reuse) 104 3) s t := by
  have known : slice Kernels.candidate.surfaceBody 104 3 = slice (body reuse) 104 3 := by
    cases reuse <;> rfl
  exact pin ⟨ran.ran, trace _ _ _ _ (capacity104 reuse _) _ ran.safe⟩ known

private theorem capacity107 (reuse : Bool) (M : Algebra Word) :
    Transfers M RankLoop.caps (limits reuse) (slice Kernels.candidate.surfaceBody 107 2) := by
  have capacityAt := sort_capacity reuse
  prove_bound_transfer capacityAt

private theorem move107 (reuse : Bool) {M : Algebra Word} {s t : State Word}
    (ran : Trace M RankLoop.caps (slice Kernels.candidate.surfaceBody 107 2) s t) :
    Trace M (limits reuse) (slice (body reuse) 107 2) s t := by
  have known : slice Kernels.candidate.surfaceBody 107 2 = slice (body reuse) 107 2 := by
    cases reuse <;> rfl
  exact pin ⟨ran.ran, trace _ _ _ _ (capacity107 reuse _) _ ran.safe⟩ known

theorem sort (M : Algebra Word) (reuse : Bool) (a : State Word) (positionAt : RankLoop.inputWords a) :
    ∃ t, Trace M (limits reuse) (slice (body reuse) 88 21) a t ∧ sortedValues t ∧ sortedIndices t := by
  obtain ⟨b, run88, ranks⟩ := ValueRankSource.execute M a positionAt
  obtain ⟨c, run93, cuts⟩ := ValueCutSource.execute M b ranks
  obtain ⟨d, run96, valuesAt, framed⟩ := SortPublish.valuesRun M c cuts
  have positionsD : RankLoop.inputWords d := fun i =>
    (framed RankLoop.dataBuffer i.val (by decide)).trans (cuts.input i)
  obtain ⟨e, run99, indexRanks⟩ := IndexRankSource.execute M d positionsD
  obtain ⟨f, run104, indexCuts⟩ := IndexCutSource.execute M e indexRanks
  obtain ⟨g, run107, indicesAt, _⟩ := SortPublish.indicesRun M f indexCuts
  have step88 := move88 reuse run88
  have step93 := move93 reuse run93
  have step96 := move96 reuse run96
  have step99 := move99 reuse run99
  have step104 := move104 reuse run104
  have step107 := move107 reuse run107

  have h := next 88 16 3 (next 88 11 5 (next 88 8 3 (next 88 5 3 step88 step93) step96) step99) step104
  have both := next 88 19 2 h step107
  have keepValues (i : Fin width) := preserved M SortPublish.values i.val
    (slice (body reuse) 99 10) (by cases reuse <;> decide +kernel) d g
    (next 99 8 2 (next 99 5 3 step99 step104) step107).ran
  exact ⟨g, both, fun i => (keepValues i).trans (valuesAt i), indicesAt⟩

private theorem carry_inputs (rest : Algebra Word) (reuse : Bool) {s t : State Word}
    (ran : Trace (machine rest) (limits reuse) (slice (body reuse) 80 42) s t)
    (prepared : Prepared "candidate_" s) : Prepared "candidate_" t := by
  exact
    { tokens := keep ran (by cases reuse <;> decide +kernel) prepared.tokens
      queryWeight := keep ran (by cases reuse <;> decide +kernel) prepared.queryWeight
      queryGain := keep ran (by cases reuse <;> decide +kernel) prepared.queryGain
      queryHeads := keep ran (by cases reuse <;> decide +kernel) prepared.queryHeads
      keyWeight := keep ran (by cases reuse <;> decide +kernel) prepared.keyWeight
      keyGain := keep ran (by cases reuse <;> decide +kernel) prepared.keyGain
      keyHeads := keep ran (by cases reuse <;> decide +kernel) prepared.keyHeads
      outputWeight := keep ran (by cases reuse <;> decide +kernel) prepared.outputWeight }

structure Result (s : State Word) : Prop where
  projection : ProjectedRun.Result "candidate_" s
  rotaryPosition : unshiftedAt s
  sortedValues : sortedValues s
  sortedIndices : sortedIndices s

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word) (input : Inputs s)
    (positionAt : RankLoop.inputWords s) :
    ∃ t, Trace (machine rest) (limits reuse) ((body reuse).take 228) s t ∧ Result t := by
  let M := machine rest
  obtain ⟨a, runA, prepared⟩ := ProjectionSource.execute rest reuse s input
  obtain ⟨b, runB, joined, _⟩ := BuildPositions.concatenate.execute M reuse a
  obtain ⟨c, runC, shifted, _⟩ := BuildPositions.addOffset.execute M reuse b joined
  have initial := pin (runA.concat (next 80 4 4 runB runC))
    (List.take_add (l := body reuse) (i := 80) (j := 8)).symm
  have positionsC : RankLoop.inputWords c := fun i =>
    (preserved M RankLoop.dataBuffer i.val _ (by cases reuse <;> decide +kernel) s c initial.ran).trans
      (positionAt i)
  obtain ⟨d, runD, sorted, sortedIndex⟩ := sort M reuse c positionsC
  have positionsD : RankLoop.inputWords d := fun i =>
    (preserved M RankLoop.dataBuffer i.val _ (by cases reuse <;> decide +kernel) c d runD.ran).trans
      (positionsC i)
  have shiftedD : BuildPositions.shiftedAt d := fun i =>
    (preserved M BuildPositions.shifted i.val _ (by cases reuse <;> decide +kernel) c d runD.ran).trans
      (shifted i)
  obtain ⟨e, runE, gathered, frameE⟩ := BuildPositions.gather.execute M reuse d shiftedD positionsD
  obtain ⟨f, runF, rotary, frameF⟩ := BuildPositions.subtractOffset.execute M reuse e gathered
  have positionsF : RankLoop.inputWords f := fun i =>
    (frameF RankLoop.dataBuffer i.val (by decide)).trans
      ((frameE RankLoop.dataBuffer i.val (by decide)).trans (positionsD i))
  have beforeTokens := next 80 33 4 (next 80 29 4 (next 80 8 21 (next 80 4 4 runB runC) runD) runE) runF
  have tokensF := keep beforeTokens (by cases reuse <;> decide +kernel) prepared.tokens
  obtain ⟨g, runG, gatheredTokens, _⟩ := TokenReorder.execute rest reuse f positionsF (fun i hi => tokensF i (by omega))
  have beforeProjection := next 80 37 5 beforeTokens runG
  obtain ⟨t, runT, projected⟩ := CandidateProjection.execute rest reuse g
    (carry_inputs rest reuse beforeProjection prepared) gatheredTokens
  have tail := next 80 42 106 beforeProjection runT
  have posToEnd := next 117 5 106 runG runT
  have sortingToEnd := next 109 8 111 (next 109 4 4 runE runF) posToEnd
  refine ⟨t, pin (runA.concat tail) (List.take_add (l := body reuse) (i := 80) (j := 148)).symm,
    ⟨projected, ?_, ?_, ?_⟩⟩
  · intro i
    exact (preserved M BuildPositions.unshifted i.val _ (by cases reuse <;> decide +kernel) f t posToEnd.ran).trans
      (rotary i)
  · intro i
    exact (preserved M SortPublish.values i.val _ (by cases reuse <;> decide +kernel) d t sortingToEnd.ran).trans
      (sorted i)
  · intro i
    exact (preserved M SortPublish.indices i.val _ (by cases reuse <;> decide +kernel) d t sortingToEnd.ran).trans
      (sortedIndex i)

#axiomsClean sort
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix
