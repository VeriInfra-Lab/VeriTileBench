import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.QueryHeadRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.RotarySource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.RotaryExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open QueryHeadWords (HeadZeros)
open RotarySource (limits slice oldBody newBody)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000

private abbrev FiniteAngles (words : Nat → FP.Value .bf16) :=
  ∀ i < 32, ∃ sign magnitude, (words i).decode = .finite sign magnitude

private theorem zero_memory_after_rename {names : Renaming} {a b : RegionName} {s : State Word}
    {n : Nat} (port : names.regions a = b) (zero : ZeroMemory s a n) :
    ZeroMemory (relabel names s) b n := by
  intro i fit
  obtain ⟨sign, observed⟩ := zero i fit
  have word := relabel_mem names s a i
  rw [port] at word
  exact ⟨sign, word.trans observed⟩

theorem candidateQuery (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 262144 QueryProjection.values)
    (cos sin : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_14" 32 (fun i => bf (cos i)))
    (sinWords : MemoryAs s "candidate_vto_copy_15" 32 (fun i => bf (sin i)))
    (cosFinite : FiniteAngles cos) (sinFinite : FiniteAngles sin) :
    ∃ t, Trace (backend rest) limits (slice newBody 250 35) s t ∧
      HeadZeros t "candidate_vcat_4" 8192 64 := by
  let names := RotarySource.CandidateQuery.names
  obtain ⟨t, ran, zero, _⟩ := QueryHeadRun.Query.execute rest (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) query) cos sin
    (source_memory (names := names) (by decide +kernel) cosWords)
    (source_memory (names := names) (by decide +kernel) sinWords) cosFinite sinFinite
  refine ⟨relabel names t, RotarySource.CandidateQuery.transport _ s t ran, ?_⟩
  intro head lane
  obtain ⟨sign, observed⟩ := zero head lane
  have word := relabel_mem names t "vcat_4" (head.val * 8192 + lane.val)
  rw [show names.regions "vcat_4" = "candidate_vcat_4" by decide +kernel] at word
  exact ⟨sign, word.trans observed⟩


theorem originalKey (rest : Algebra Word) (s : State Word)
    (key : MemoryAs s "vmm_2" 320 KeyNormalization.keyWords)
    (cos sin : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "vto_copy_14" 32 (fun i => bf (cos i)))
    (sinWords : MemoryAs s "vto_copy_15" 32 (fun i => bf (sin i)))
    (cosFinite : FiniteAngles cos) (sinFinite : FiniteAngles sin) :
    ∃ t, Trace (backend rest) limits (slice oldBody 331 35) s t ∧
      ZeroMemory t "vcat_5" 64 := by
  let names := RotarySource.ReferenceKey.names
  obtain ⟨t, ran, zero, _⟩ :=
    local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceKeyRotation.execute rest Bool.false (relabel names.symm s)
      (source_memory (names := names) (by decide +kernel) key) cos sin
      (source_memory (names := names) (by decide +kernel) cosWords)
      (source_memory (names := names) (by decide +kernel) sinWords) cosFinite sinFinite
  exact ⟨relabel names t, RotarySource.ReferenceKey.transport _ s t ran,
    zero_memory_after_rename (names := names) (by decide +kernel) zero⟩


theorem candidateKey (rest : Algebra Word) (s : State Word)
    (key : MemoryAs s "candidate_vmm_2" 320 KeyNormalization.keyWords)
    (cos sin : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_14" 32 (fun i => bf (cos i)))
    (sinWords : MemoryAs s "candidate_vto_copy_15" 32 (fun i => bf (sin i)))
    (cosFinite : FiniteAngles cos) (sinFinite : FiniteAngles sin) :
    ∃ t, Trace (backend rest) limits (slice newBody 285 35) s t ∧
      ZeroMemory t "candidate_vcat_5" 64 := by
  let names := RotarySource.CandidateKey.names
  obtain ⟨t, ran, zero, _⟩ :=
    local_mla_fa4_te_rope_thd_nonabsorb_fwd.ReferenceKeyRotation.execute rest Bool.false (relabel names.symm s)
      (source_memory (names := names) (by decide +kernel) key) cos sin
      (source_memory (names := names) (by decide +kernel) cosWords)
      (source_memory (names := names) (by decide +kernel) sinWords) cosFinite sinFinite
  exact ⟨relabel names t, RotarySource.CandidateKey.transport _ s t ran,
    zero_memory_after_rename (names := names) (by decide +kernel) zero⟩

#axiomsClean zero_memory_after_rename
#axiomsClean candidateQuery
#axiomsClean originalKey
#axiomsClean candidateKey

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.RotaryExecution

