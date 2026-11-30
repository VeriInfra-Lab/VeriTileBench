import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientScoresSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateGradientCastPass
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ScoreExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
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
    (casts : CandidateGradientCastPass.Output seq s) :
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

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateGradientScores
