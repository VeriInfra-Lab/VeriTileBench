import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateNormalizationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateLogSumExp

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidatePackedLogits (logitCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody
abbrev backend := local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend
abbrev logSumExp := local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.logSumExp

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word) (rows : MemoryAs s "candidate_vcat_2" 132096 logitCell) :
    ∃ t, Trace (backend rest) limits ((body.drop 363).take 11) s t ∧
      MemoryAs t "candidate_vlogsumexp" 1024 (fun i => fp (logSumExp ⟨i % 128, Nat.mod_lt _ (by decide)⟩)) := by
  let names := CandidateNormalizationSource.LogFirst.names
  let seed := relabel names.symm s
  have inputs : MemoryAs seed "candidate_vcat_7" 132096 logitCell :=
    source_memory (names := names) (source := "candidate_vcat_7") (by decide +kernel) rows
  obtain ⟨t, ran, words⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.execute rest .first seed inputs
  exact ⟨relabel names t, CandidateNormalizationSource.LogFirst.transport (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vlogsumexp") (by decide +kernel) words⟩

#axiomsClean first

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word) (rows : MemoryAs s "candidate_vcat_3" 132096 logitCell) :
    ∃ t, Trace (backend rest) limits ((body.drop 467).take 11) s t ∧
      MemoryAs t "candidate_vlogsumexp_1" 1024 (fun i => fp (logSumExp ⟨i % 128, Nat.mod_lt _ (by decide)⟩)) := by
  let names := CandidateNormalizationSource.LogSecond.names
  let seed := relabel names.symm s
  have inputs : MemoryAs seed "candidate_vcat_8" 132096 logitCell :=
    source_memory (names := names) (source := "candidate_vcat_8") (by decide +kernel) rows
  obtain ⟨t, ran, words⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.execute rest .second seed inputs
  exact ⟨relabel names t, CandidateNormalizationSource.LogSecond.transport (backend rest) s t ran,
    target_memory (names := names) (target := "candidate_vlogsumexp_1") (by decide +kernel) words⟩

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateLogSumExp
