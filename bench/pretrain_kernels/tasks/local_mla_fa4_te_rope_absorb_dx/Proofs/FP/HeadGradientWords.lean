import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateRotaryGradient
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.HeadGradientWords

open local_mla_fa4_absorb_dx
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScoreSource (body limits slice)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 11000000

private abbrev machine (rest : Algebra Word) := backend (withBf16Add (withBf16Negate rest))

theorem stitch {M : Algebra Word} {s a t : State Word} (start front last : Nat)
    (first : Trace M limits (slice body start front) s a)
    (tail : Trace M limits (slice body (start + front) last) a t) :
    Trace M limits (slice body start (front + last)) s t := by
  have source : slice body start front ++ slice body (start + front) last =
      slice body start (front + last) := by
    simpa only [slice, List.drop_drop, Nat.add_comm start front] using
      (List.take_add (l := body.drop start) (i := front) (j := last)).symm
  exact pin (first.concat tail) source

theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {v : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (data i hi)

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem heads (rest : Algebra Word) (s : State Word)
    (key : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16))
    (value : MemoryAs s "candidate_vcat_9" 262144 (fun _ => bf plus16))
    (heads : CandidateHeadGradientWords.Coefficients s) :
    ∃ t, Trace (machine rest) limits (slice body 687 19) s t ∧
      MemoryAs t "candidate_vsum_3" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_14" 131072 (fun _ => bf plus16) := by
  obtain ⟨s693, headReduction, w687⟩ := CandidateDense.Stage687.execute_zero rest s
    key
  have run687 : Trace (machine rest) limits (slice body 687 6) s s693 :=
    Eq.mpr (congrArg (fun engine => Trace engine limits (slice body 687 6) s s693)
      (local_mla_fa4_hd256_absorb_dx.BackendAgreement.candidate_models
        (withBf16Add (withBf16Negate rest)))) headReduction
  obtain ⟨s697, run693, w693⟩ := CandidateHeadGradientWords.execute (withBf16Add (withBf16Negate rest)) .key s693
    (keep run687 (by decide +kernel) key) (keep run687 (by decide +kernel) heads)
  have through697 := stitch 687 6 4 run687 run693
  obtain ⟨s701, run697, w697⟩ := CandidateHeadGradientWords.execute (withBf16Add (withBf16Negate rest)) .value s697
    (keep through697 (by decide +kernel) value) (keep through697 (by decide +kernel) heads)
  have through701 := stitch 687 10 4 through697 run697
  obtain ⟨s706, run701, w701⟩ := CandidateDense.Stage701.execute_zero rest s701
    (keep run697 (by decide +kernel) w693) w697
  have through706 := stitch 687 14 5 through701 run701
  exact ⟨s706, through706, (keep (run693.concat (run697.concat run701)) (by decide +kernel) w687), w701⟩

theorem joinedSource :
    slice body 672 5 ++ (slice body 677 5 ++ slice body 682 5) = slice body 672 15 := rfl

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.candidate in
theorem join (rest : Algebra Word) (s : State Word) (first : CandidateInputAdjoint.Ready .first s) (second : CandidateInputAdjoint.Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice body 672 15) s t ∧ CandidateBackward.Joined t := by
  obtain ⟨a, queries, q⟩ := CandidateGradientJoin.execute rest .query s first.query second.query
  obtain ⟨b, keys, k⟩ := CandidateGradientJoin.execute rest .key a
    (keep queries (by decide +kernel) first.key) (keep queries (by decide +kernel) second.key)
  have firstTwo := queries.concat keys
  obtain ⟨t, values, v⟩ := CandidateGradientJoin.execute rest .value b
    (keep firstTwo (by decide +kernel) first.value) (keep firstTwo (by decide +kernel) second.value)
  exact ⟨t, pin (queries.concat (keys.concat values)) joinedSource,
    ⟨keep (keys.concat values) (by decide +kernel) q, keep values (by decide +kernel) k, v⟩⟩

#axiomsClean heads
#axiomsClean join
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.HeadGradientWords
