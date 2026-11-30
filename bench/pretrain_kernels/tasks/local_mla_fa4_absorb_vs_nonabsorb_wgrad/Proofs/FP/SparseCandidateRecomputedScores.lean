import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientScoresSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientCastPass
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseEarlyAdjoint.Casts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseEarlyAdjoint.Probabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientNormalizeWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateRecomputedScores

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateProjections (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp newCausalWord candidateFirstScorePorts)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (covered)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateGradientScoresSource (body former limits slice)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

def offset : Sequence → Nat
  | .first => 451
  | .second => 574

def output : Sequence → RegionName
  | .first => "candidate_vmasked_fill_6"
  | .second => "candidate_vmasked_fill_7"

private theorem fits : ∀ r n, (r,n) ∈ candidateFirstScorePorts →
    n ≤ sourceBounds local_mla_fa4_nonabsorb_sink_fwd.ScoreSource.firstScoreNames former r :=
  covered (by decide +kernel)

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (casts : SparseCandidateCasts.Output seq s) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice body (offset seq) 26) s t ∧
      MemoryAs t (output seq) 131072 (fun i => fp (newCausalWord i)) := by
  let numerical := withKeyWidth (CandidateScores.argument rest)
  cases seq
  · let registerMap := CandidateGradientScoresSource.First.names
    obtain ⟨t, checked, words, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution.firstScore numerical former
      (relabel registerMap.symm s) fits
      (source_memory (names := registerMap) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_36")
        (by decide +kernel) casts.query)
      (source_memory (names := registerMap) (source := "candidate_vto_copy_23") (target := "candidate_vto_copy_37")
        (by decide +kernel) casts.key)
    exact ⟨relabel registerMap t,
      CandidateGradientScoresSource.First.transfer (CandidateScores.backend rest) s t checked,
      target_memory (names := registerMap) (source := "candidate_vmasked_fill_2") (target := "candidate_vmasked_fill_6")
        (by decide +kernel) words⟩
  · let registerMap := CandidateGradientScoresSource.Second.names
    obtain ⟨t, checked, words, _⟩ := local_mla_fa4_nonabsorb_sink_fwd.ScoreExecution.firstScore numerical former
      (relabel registerMap.symm s) fits
      (source_memory (names := registerMap) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_44")
        (by decide +kernel) casts.query)
      (source_memory (names := registerMap) (source := "candidate_vto_copy_23") (target := "candidate_vto_copy_45")
        (by decide +kernel) casts.key)
    exact ⟨relabel registerMap t,
      CandidateGradientScoresSource.Second.transfer (CandidateScores.backend rest) s t checked,
      target_memory (names := registerMap) (source := "candidate_vmasked_fill_2") (target := "candidate_vmasked_fill_7")
        (by decide +kernel) words⟩

private abbrev start := CandidateSparseEarlyAdjoint.targetBody

open CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

private theorem layout :
    slice body 451 26 ++ slice body 477 10 =
      CandidateSparseEarlyAdjoint.slice CandidateSparseEarlyAdjoint.donorBody 451 36 := rfl

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (walk : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i inside => (preserved M r i code frame s t walk.ran).trans (data i inside)

theorem early (rest : Algebra Word) (s : State Word) (input : SparseCandidateAttention.Ready s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds ((start.drop 426).take 61) s t ∧
      MemoryAs t "candidate_vexp" 131072
        (fun i => fp (CandidateGradientNormalizeWords.probability i)) ∧
      MemoryAs t "candidate_vto_copy_40" 131072 (fun i => fp (SparseCandidateCasts.wideUpstream .first i)) ∧
      MemoryAs t "candidate_vto_copy_39" 131072 (fun _ => fp zero32) ∧
      MemoryAs t "candidate_vto_copy_41" 131072 (fun _ => fp zero32) ∧
      SparseCandidateCasts.WideHeads t "candidate_vto_copy_37" Bool.true := by
  let names := CandidateSparseEarlyAdjoint.names
  let source := relabel names.symm s
  have prepared : SparseCandidateCasts.Input source := by
    exact ⟨source_memory (names := names) (by decide +kernel) input.query,
      source_memory (names := names) (by decide +kernel) input.key,
      source_memory (names := names) (by decide +kernel) input.values,
      source_memory (names := names) (by decide +kernel) input.upstream,
      source_memory (names := names) (by decide +kernel) input.joinedValues⟩
  have saved : CandidateGradientNormalizeWords.LogNormalizers source :=
    source_memory (names := names) (by decide +kernel)
      (CandidateGradientNormalizeWords.normalizers s input.normalizers)
  obtain ⟨a, casts, castWords⟩ := SparseCandidateCasts.execute rest .first source prepared
  obtain ⟨b, score, logits⟩ := execute rest .first a castWords
  have stable := casts.concat score
  obtain ⟨t, rebuilt, probability⟩ := CandidateGradientNormalizeWords.execute rest b .first logits
    (keep stable (by decide +kernel) saved)
  have walk := CandidateSparseEarlyAdjoint.Casts.transport (backend rest) s a casts
  have inverse : relabel names.symm (relabel names a) = a := relabel_inverse names.symm a
  have tail := CandidateSparseEarlyAdjoint.Probabilities.transport (backend rest) (relabel names a) t
    (by
      rw [inverse]
      exact pin (score.concat rebuilt) layout)
  have exactCode :
      ((start.drop 426).take 25) ++ ((start.drop 451).take 36) = (start.drop 426).take 61 := by
    rw [← List.drop_drop (i := 25) (j := 426), ← List.take_add]
  have upstream := target_memory (names := names) (source := "candidate_vto_copy_39")
    (target := "candidate_vto_copy_40") (by decide +kernel) castWords.gradient
  have values := target_memory (names := names) (source := "candidate_vto_copy_38")
    (target := "candidate_vto_copy_39") (by decide +kernel) castWords.value
  have joined := target_memory (names := names) (source := "candidate_vto_copy_40")
    (target := "candidate_vto_copy_41") (by decide +kernel) castWords.output
  have query := target_memory (names := names) (source := "candidate_vto_copy_36")
    (target := "candidate_vto_copy_37") (by decide +kernel) castWords.query
  exact ⟨relabel names t, pin (walk.concat tail) exactCode,
    target_memory (names := names) (by decide +kernel) probability,
    retain tail (by decide +kernel) upstream, retain tail (by decide +kernel) values,
    retain tail (by decide +kernel) joined, retain tail (by decide +kernel) query⟩

#axiomsClean early
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateRecomputedScores
