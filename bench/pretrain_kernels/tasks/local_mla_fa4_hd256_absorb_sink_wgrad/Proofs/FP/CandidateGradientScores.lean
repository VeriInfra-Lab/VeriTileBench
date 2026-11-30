import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp headLane32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_absorb_sink_dsink
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

abbrev HeadWords (s : State Word) (r : RegionName) (query : Bool) :=
  MemoryAs s r 262144 (fun i => fp (headLane32 query (decide (i % 256 = 0))))

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word)
    (query : HeadWords s "candidate_vto_copy_43" Bool.true)
    (key : HeadWords s "candidate_vto_copy_44" Bool.false) :
    ∃ t, Trace (backend rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop 481).take 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_6" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := CandidateGradientScoreSource.First.names
  let seed := relabel names.symm s
  have q : CandidateScoreHeads.QueryFP32 seed :=
    source_memory (names := names) (source := "candidate_vto_copy_35") (by decide +kernel) query
  have k : CandidateScoreHeads.KeyFP32 seed :=
    source_memory (names := names) (source := "candidate_vto_copy_36") (by decide +kernel) key
  obtain ⟨t, ran, words⟩ := CandidateScores.first (withBf16Sums (withKeyWidth (withLog rest))) seed q k
  exact ⟨relabel names t, CandidateGradientScoreSource.First.transport (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vmasked_fill_6") (by decide +kernel) words⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word)
    (query : HeadWords s "candidate_vto_copy_52" Bool.true)
    (key : HeadWords s "candidate_vto_copy_53" Bool.false) :
    ∃ t, Trace (backend rest) WitnessInput.bounds ((Kernels.candidate.surfaceBody.drop 590).take 26) s t ∧
      MemoryAs t "candidate_vmasked_fill_7" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := CandidateGradientScoreSource.Second.names
  let seed := relabel names.symm s
  have q : CandidateScoreHeads.QueryFP32 seed :=
    source_memory (names := names) (source := "candidate_vto_copy_35") (by decide +kernel) query
  have k : CandidateScoreHeads.KeyFP32 seed :=
    source_memory (names := names) (source := "candidate_vto_copy_36") (by decide +kernel) key
  obtain ⟨t, ran, words⟩ := CandidateScores.first (withBf16Sums (withKeyWidth (withLog rest))) seed q k
  exact ⟨relabel names t, CandidateGradientScoreSource.Second.transport (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vmasked_fill_7") (by decide +kernel) words⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientScores
