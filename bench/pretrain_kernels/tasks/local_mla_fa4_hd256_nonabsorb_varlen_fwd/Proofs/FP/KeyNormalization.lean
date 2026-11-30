import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.KeyNormalizationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.KeyNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16 initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open KeyNormalizationSource (limits slice)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

abbrev keyWords (i : Nat) := bf (initialLatent (decide (i % 320 < 256)))

theorem original (rest : Algebra Word) (s : State Word)
    (input : ProjectionPrefix.Prepared "" s) :
    ∃ t, Trace (backend rest) limits (slice Kernels.original.surfaceBody 239 49) s t ∧
      MemoryAs t "vmm_2" 40960 keyWords ∧
      MemoryAs t "vto_copy_21" 32768 (fun _ => bf one16) := by
  let names := KeyNormalizationSource.Reference.names
  obtain ⟨t, ran, projected, normalized⟩ :=
    local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyRun.candidate (primitive rest) Bool.false (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) input.tokens)
    (source_memory (names := names) (by decide +kernel) input.keyWeights)
    (source_memory (names := names) (by decide +kernel) input.keyNorm)
  exact ⟨relabel names t, KeyNormalizationSource.Reference.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) projected,
    target_memory (names := names) (by decide +kernel) normalized⟩

theorem candidate (rest : Algebra Word) (s : State Word)
    (input : ProjectionPrefix.Prepared "candidate_" s) :
    ∃ t, Trace (backend rest) limits (slice Kernels.candidate.surfaceBody 201 49) s t ∧
      MemoryAs t "candidate_vmm_2" 40960 keyWords ∧
      MemoryAs t "candidate_vto_copy_21" 32768 (fun _ => bf one16) := by
  let names := KeyNormalizationSource.Candidate.names
  obtain ⟨t, ran, projected, normalized⟩ :=
    local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyRun.candidate (primitive rest) Bool.false (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) input.tokens)
    (source_memory (names := names) (by decide +kernel) input.keyWeights)
    (source_memory (names := names) (by decide +kernel) input.keyNorm)
  exact ⟨relabel names t, KeyNormalizationSource.Candidate.transport _ s t ran,
    target_memory (names := names) (by decide +kernel) projected,
    target_memory (names := names) (by decide +kernel) normalized⟩

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.KeyNormalization

