import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateFirstScoreDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateProjections
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateAttentionScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogWord

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateScores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp headLane MemoryAs newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreSource (body slice limits)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 7800000

abbrev argument (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums (withLog rest))

abbrev backend (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_dsink.SinkPreparation.backend (withLog rest)

abbrev Query (s : State Word) :=
  MemoryAs s "candidate_vcat_3" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

abbrev Key (s : State Word) :=
  MemoryAs s "candidate_vcat_4" 393216 (fun i => bf (headLane Bool.false (decide (i % 192 = 0))))

attribute [local irreducible] relabel in
theorem first (rest : Algebra Word) (s : State Word)
    (projected : CandidateProjections.KeyWords s)
    (query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16))
    (keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice body 272 46) s t ∧
      MemoryAs t "candidate_vmasked_fill_4" 131072 (fun i => fp (newCausalWord i)) ∧ Query t ∧ Key t := by
  let registerMap := CandidateScoreSource.First.names
  have keys : MemoryAs s "candidate_vbmm_4" 262144
      (fun i => bf (headLane Bool.false (decide (i % 128 = 0)))) := by
    intro i live
    have index : i % 1024 % 128 = i % 128 := by omega
    simpa only [local_mla_fa4_absorb_sink_dsink.CandidateKeyValue.Key.outputWord, index] using projected i live
  obtain ⟨t, ran, mask, queries, keyWords⟩ := local_mla_fa4_absorb_sink_dsink.PlainFirstScore.execute (withLog rest)
    (relabel registerMap.symm s)
    (source_memory (names := registerMap) (source := "candidate_vmm_1") (target := "candidate_vmm_1") (by decide +kernel) query)
    (source_memory (names := registerMap) (source := "candidate_vbmm_4") (target := "candidate_vbmm_4") (by decide +kernel) keys)
    (source_memory (names := registerMap) (source := "candidate_vcat") (target := "candidate_vcat") (by decide +kernel) queryRotary)
    (source_memory (names := registerMap) (source := "candidate_vcat_1") (target := "candidate_vcat_1") (by decide +kernel) keyRotary)
  exact ⟨relabel registerMap t, CandidateScoreSource.First.transfer (backend rest) s t ran,
    target_memory (names := registerMap) (source := "candidate_vmasked_fill_4") (target := "candidate_vmasked_fill_4") (by decide +kernel) mask,
    target_memory (names := registerMap) (source := "candidate_vcat_5") (target := "candidate_vcat_3") (by decide +kernel) queries,
    target_memory (names := registerMap) (source := "candidate_vcat_6") (target := "candidate_vcat_4") (by decide +kernel) keyWords⟩

attribute [local irreducible] relabel in
theorem second (rest : Algebra Word) (s : State Word) (query : Query s) (key : Key s) :
    ∃ t, Trace (backend rest) limits (slice body 349 36) s t ∧
      MemoryAs t "candidate_vmasked_fill_5" 131072 (fun i => fp (newCausalWord i)) := by
  let registerMap := CandidateScoreSource.Second.names
  obtain ⟨t, ran, mask⟩ := local_mla_fa4_absorb_sink_dsink.CandidateAttentionScores.second (withLog rest)
    (relabel registerMap.symm s)
    (source_memory (names := registerMap) (source := "candidate_vcat_5") (target := "candidate_vcat_3") (by decide +kernel) query)
    (source_memory (names := registerMap) (source := "candidate_vcat_6") (target := "candidate_vcat_4") (by decide +kernel) key)
  exact ⟨relabel registerMap t, CandidateScoreSource.Second.transfer (backend rest) s t ran,
    target_memory (names := registerMap) (source := "candidate_vmasked_fill_5") (target := "candidate_vmasked_fill_5") (by decide +kernel) mask⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateScores
