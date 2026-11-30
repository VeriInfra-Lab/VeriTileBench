import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateTrigSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceTrigonometry

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateTrigonometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReferenceTrigonometry (narrow cosine sine)
open CandidateTrigSource (slice targetBody limits names)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12500000

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (position : s.mem "candidate_vcat" 0 = Cell.mk .int 0)
    (input : MemoryAs s "candidate_vmul_8" 32 (fun _ => fp zero32)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 109 35) s t ∧
      MemoryAs t "candidate_vto_copy_14" 32 (fun _ => bf (narrow cosine)) ∧
      MemoryAs t "candidate_vto_copy_15" 32 (fun _ => bf (narrow sine)) := by
  have pos : (relabel names.symm s).mem "vcat" 0 = Cell.mk .int 0 :=
    (relabel_mem names.symm s "candidate_vcat" 0).trans position
  obtain ⟨t, ran, cos, sin⟩ := ReferenceTrigonometry.execute rest (relabel names.symm s)
    pos (source_memory (names := names) rfl input)
  exact ⟨relabel names t, CandidateTrigSource.Execute.transport (backend rest) s t ran,
    target_memory (names := names) rfl cos, target_memory (names := names) rfl sin⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateTrigonometry
