import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.ReferenceParameters.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.CandidateParameters.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ParameterPreparation
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

open ReferenceParameters in
attribute [local irreducible] relabel Kernels.original in
theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (allTokens : MemoryAs s "input0" 147456 (fun i => bf (tokens i))) :
    ∃ t, Trace (backend rest) limits (targetBody.take 80) s t ∧ Prepared "" t ∧
      MemoryAs t "input0" 147456 (fun i => bf (tokens i)) := by
  have mapped : Inputs (relabel names.symm s) :=
    ⟨source_memory (names := names) (by decide +kernel) input.wq,
      source_memory (names := names) (by decide +kernel) input.gq,
      source_memory (names := names) (by decide +kernel) input.projQ,
      source_memory (names := names) (by decide +kernel) input.wk,
      source_memory (names := names) (by decide +kernel) input.gk,
      source_memory (names := names) (by decide +kernel) input.projK,
      source_memory (names := names) (by decide +kernel) input.wo,
      source_memory (names := names) (by decide +kernel) input.tokens⟩
  obtain ⟨u, run, ready⟩ := local_mla_fa4_te_rope_absorb_fwd.ProjectionRun.original (withSincos rest) _ mapped
  have ran := Block.transport (backend rest) s u run
  refine ⟨_, ran, ?_, keep ran (by decide +kernel) allTokens⟩
  exact ⟨target_memory (names := names) (by decide +kernel) ready.tokens,
    target_memory (names := names) (by decide +kernel) ready.queryWeight,
    target_memory (names := names) (by decide +kernel) ready.queryGain,
    target_memory (names := names) (by decide +kernel) ready.queryHeads,
    target_memory (names := names) (by decide +kernel) ready.keyWeight,
    target_memory (names := names) (by decide +kernel) ready.keyGain,
    target_memory (names := names) (by decide +kernel) ready.keyHeads,
    target_memory (names := names) (by decide +kernel) ready.outputWeight⟩

open CandidateParameters in
attribute [local irreducible] relabel Kernels.candidate in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (allTokens : MemoryAs s "input0" 147456 (fun i => bf (tokens i))) :
    ∃ t, Trace (backend rest) limits (targetBody.take 80) s t ∧ Prepared "candidate_" t ∧
      MemoryAs t "input0" 147456 (fun i => bf (tokens i)) := by
  have mapped : Inputs (relabel names.symm s) :=
    ⟨source_memory (names := names) (by decide +kernel) input.wq,
      source_memory (names := names) (by decide +kernel) input.gq,
      source_memory (names := names) (by decide +kernel) input.projQ,
      source_memory (names := names) (by decide +kernel) input.wk,
      source_memory (names := names) (by decide +kernel) input.gk,
      source_memory (names := names) (by decide +kernel) input.projK,
      source_memory (names := names) (by decide +kernel) input.wo,
      source_memory (names := names) (by decide +kernel) input.tokens⟩
  obtain ⟨u, run, ready⟩ := local_mla_fa4_te_rope_absorb_fwd.ProjectionRun.candidate (withSincos rest) _ mapped
  have ran := Block.transport (backend rest) s u run
  refine ⟨_, ran, ?_, keep ran (by decide +kernel) allTokens⟩
  exact ⟨target_memory (names := names) (by decide +kernel) ready.tokens,
    target_memory (names := names) (by decide +kernel) ready.queryWeight,
    target_memory (names := names) (by decide +kernel) ready.queryGain,
    target_memory (names := names) (by decide +kernel) ready.queryHeads,
    target_memory (names := names) (by decide +kernel) ready.keyWeight,
    target_memory (names := names) (by decide +kernel) ready.keyGain,
    target_memory (names := names) (by decide +kernel) ready.keyHeads,
    target_memory (names := names) (by decide +kernel) ready.outputWeight⟩
#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.ParameterPreparation
