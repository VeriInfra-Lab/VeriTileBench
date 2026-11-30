import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.QueryNormalizationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQuerySeed
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model sixteen16 one16 initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open QueryNormalizationSource (donor former limits slice)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000

private theorem partition :
    slice donor 80 8 ++ slice donor 88 41 = slice donor 80 49 := rfl

private theorem execute_source (M : Algebra Word) (s : State Word)
    (input : MemoryAs s "input0" 65536 (fun i => bf (tokens i)))
    (projection : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (if i % 512 = 0 then sixteen16 else plus16)))
    (gain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)) :
    ∃ t, Trace (model M) former (slice donor 80 49) s t ∧
      MemoryAs t "candidate_vto_copy_21" 32768 (fun _ => bf one16) := by
  have weights : MemoryAs s "candidate_vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i inside
    by_cases selected : i % 512 = 0
    · simpa only [initialLatent, decide_eq_true selected, if_pos selected, if_true]
        using projection i inside
    · simpa only [initialLatent, decide_eq_false selected, if_neg selected, if_false]
        using projection i inside
  obtain ⟨a, dot, keep, seed⟩ := CandidateQuerySeed.execute M Bool.false former s
    input weights (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gainAtA : MemoryAs a "candidate_vto_copy_1" 256 (fun _ => bf one16) :=
    fun i inside => (keep _ i (Or.inl (by decide))).trans (gain i inside)
  obtain ⟨t, norm, words, _⟩ := CandidateQueryNorm.execute M Bool.false a seed gainAtA
  exact ⟨t, pin (dot.concat norm) partition, words⟩

#axiomsClean partition
#axiomsClean execute_source

theorem reference (rest : Algebra Word) (s : State Word) (data : ProjectionPrefix.Prepared "" s) :
    ∃ t, Trace (backend rest) limits (slice Kernels.original.surfaceBody 182 49) s t ∧
      MemoryAs t "vto_copy_19" 32768 (fun _ => bf one16) := by
  let names := QueryNormalizationSource.Reference.names
  have tokensAtSource : MemoryAs (relabel names.symm s) "input0" 65536 (fun i => bf (tokens i)) :=
    source_memory (names := names) (by decide +kernel) (fun i inside => data.tokens i (by omega))
  obtain ⟨t, ran, words⟩ := execute_source (primitive rest) (relabel names.symm s)
    tokensAtSource
    (source_memory (names := names) (by decide +kernel) data.queryWeights)
    (source_memory (names := names) (by decide +kernel) data.queryNorm)
  exact ⟨relabel names t, QueryNormalizationSource.Reference.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean reference

theorem candidate (rest : Algebra Word) (s : State Word)
    (data : ProjectionPrefix.Prepared "candidate_" s) :
    ∃ t, Trace (backend rest) limits (slice Kernels.candidate.surfaceBody 144 49) s t ∧
      MemoryAs t "candidate_vto_copy_19" 32768 (fun _ => bf one16) := by
  let names := QueryNormalizationSource.Candidate.names
  have tokensAtSource : MemoryAs (relabel names.symm s) "input0" 65536 (fun i => bf (tokens i)) :=
    source_memory (names := names) (by decide +kernel) (fun i inside => data.tokens i (by omega))
  obtain ⟨t, ran, words⟩ := execute_source (primitive rest) (relabel names.symm s)
    tokensAtSource
    (source_memory (names := names) (by decide +kernel) data.queryWeights)
    (source_memory (names := names) (by decide +kernel) data.queryNorm)
  exact ⟨relabel names t, QueryNormalizationSource.Candidate.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryNormalization

