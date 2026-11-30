import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateInputAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientJoin

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateScoreSource (body limits slice)
open CandidateScores (backend)
open CandidateProjections (keep)
open CandidateSavedState (Saved)
open CandidateInputAdjoint (Ready)
open CandidateAdjointNarrow (output)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 9700000

structure Joined (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_7" 393216 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vcat_9" 262144 (fun _ => bf plus16)

private def phase : Sequence → Nat
  | .first => 426
  | .second => 549

private theorem phaseSource (seq : Sequence) :
    slice body (CandidateGradientCastPass.offset seq .query) 25 ++
      (slice body (CandidateGradientScores.offset seq) 61 ++
       slice body (CandidateInputAdjoint.QueryPass.offset seq) 37) =
    slice body (phase seq) 123 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
private theorem executePhase (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (input : CandidateGradientCastPass.Input s) (saved : CandidateDeltas.LogNormalizers s) :
    ∃ t, Trace (backend rest) limits (slice body (phase seq) 123) s t ∧ Ready seq t := by
  obtain ⟨a, casts, words⟩ := CandidateGradientCastPass.execute rest seq s input
  obtain ⟨b, adjoints, delta, weights, widened⟩ := CandidateDeltas.execute rest seq a words
    (keep casts (by cases seq <;> decide +kernel) saved)
  obtain ⟨t, applied, partials⟩ := CandidateInputAdjoint.execute rest seq b widened delta weights
  exact ⟨t, pin (casts.concat (adjoints.concat applied)) (phaseSource seq), partials⟩

private theorem joinedSource :
    slice body 672 5 ++ (slice body 677 5 ++ slice body 682 5) = slice body 672 15 := rfl

attribute [local irreducible] Kernels.candidate in
private theorem join (rest : Algebra Word) (s : State Word) (first : Ready .first s) (second : Ready .second s) :
    ∃ t, Trace (backend rest) limits (slice body 672 15) s t ∧ Joined t := by
  obtain ⟨a, queries, q⟩ := CandidateGradientJoin.execute rest .query s first.query second.query
  obtain ⟨b, keys, k⟩ := CandidateGradientJoin.execute rest .key a
    (keep queries (by decide +kernel) first.key) (keep queries (by decide +kernel) second.key)
  have firstTwo := queries.concat keys
  obtain ⟨t, values, v⟩ := CandidateGradientJoin.execute rest .value b
    (keep firstTwo (by decide +kernel) first.value) (keep firstTwo (by decide +kernel) second.value)
  exact ⟨t, pin (queries.concat (keys.concat values)) joinedSource,
    ⟨keep (keys.concat values) (by decide +kernel) q, keep values (by decide +kernel) k, v⟩⟩

private theorem attentionSource :
    slice body 426 123 ++ (slice body 549 123 ++ slice body 672 15) = slice body 426 261 := rfl

theorem preserveSaved {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    (run : Trace M limits code s t)
    (stable : (["candidate_vto_copy_16", "candidate_vrsqrt", "candidate_vto_copy_18", "candidate_vrsqrt_1",
       "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy", "candidate_vto_copy_2",
       "candidate_vto_copy_3"] : List RegionName).all
      (fun r => code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids r)) = Bool.true)
    (saved : Saved s) : Saved t :=
  ⟨keep run (List.all_eq_true.mp stable _ (by simp)) saved.queryInput,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.queryNorm,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.keyInput,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.keyNorm,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.queryGain,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.keyGain,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.queryWeight,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.queryHeads,
    keep run (List.all_eq_true.mp stable _ (by simp)) saved.keyWeight⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (forward : CandidateForward.Ready s) :
    ∃ t, Trace (backend rest) limits (slice body 426 261) s t ∧ Joined t ∧ Saved t ∧
      CandidatePrelude.HeadWeights t := by
  have normalizers := CandidateGradientNormalizeWords.normalizers s forward.normalizers
  have inputs : CandidateGradientCastPass.Input s :=
    ⟨forward.query, forward.key, forward.values, forward.upstream, forward.joinedValues⟩
  obtain ⟨a, first, partialsA⟩ := executePhase rest .first s inputs normalizers
  have again : CandidateGradientCastPass.Input a :=
    ⟨keep first (by decide +kernel) inputs.query, keep first (by decide +kernel) inputs.key,
     keep first (by decide +kernel) inputs.value, keep first (by decide +kernel) inputs.gradient,
     keep first (by decide +kernel) inputs.output⟩
  obtain ⟨b, second, partialsB⟩ := executePhase rest .second a again (keep first (by decide +kernel) normalizers)
  have firstAtB : Ready .first b :=
    ⟨keep second (by decide +kernel) partialsA.query,
      keep second (by decide +kernel) partialsA.key, keep second (by decide +kernel) partialsA.value⟩
  obtain ⟨t, joined, result⟩ := join rest b firstAtB partialsB
  have ran := pin (first.concat (second.concat joined)) attentionSource
  exact ⟨t, ran, result, preserveSaved ran (by decide +kernel) forward.saved,
    keep ran (by decide +kernel) forward.headWeights⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateBackward
