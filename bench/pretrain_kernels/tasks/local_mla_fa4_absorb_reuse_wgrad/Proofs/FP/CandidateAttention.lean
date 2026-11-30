import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.ReuseAttentionSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.ReuseAttentionSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_wgrad.Proofs.FP.ReuseAttentionSource.Readout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateAttention

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_absorb_lseonly_dx
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReuseAttentionSource (donorBody targetBody former limits names slice)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000

abbrev LogSumExp := local_mla_fa4_absorb_reuse_dx.CandidateAttention.LogSumExp

private theorem layout (p : List ComputeStmt) :
    slice p 260 94 ++ (slice p 354 94 ++ slice p 448 14) = slice p 260 202 := by
  unfold slice
  rw [← List.drop_drop (i := 94) (j := 354), ← List.take_add,
    ← List.drop_drop (i := 94) (j := 260), ← List.take_add]

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : CandidatePreparation.CandidateAdapted.Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 260 202) s t ∧
      ForwardHeadValues.Output t ∧ LogSumExp t := by
  let M := backend rest
  obtain ⟨t, previous, data, lse⟩ :=
    local_mla_fa4_absorb_reuse_dx.CandidateAttention.execute rest (relabel names.symm s)
      ⟨source_memory (names := names) (by decide +kernel) input.queryRotation,
        source_memory (names := names) (by decide +kernel) input.keyRotation,
        source_memory (names := names) (by decide +kernel) input.absorbedQuery,
        source_memory (names := names) (by decide +kernel) input.keyLatent,
        source_memory (names := names) (by decide +kernel) input.keyHeads,
        source_memory (names := names) (by decide +kernel) input.outputWeight⟩
  open ReuseAttentionSource in
  have binding : ProgramCorrespondence names (slice donorBody 260 202) (slice targetBody 260 202) := by
    rw [← layout donorBody, ← layout targetBody]
    exact join First.correspondence (join Second.correspondence Readout.correspondence)
  have capacities : Transfers M former (sourceBounds names limits) (slice donorBody 260 202) := by
    rw [← layout donorBody]
    exact append (First.bounded M) (append (Second.bounded M) (Readout.bounded M))
  exact ⟨relabel names t, transfer M _ _ s t binding capacities previous,
    target_memory (names := names) (by decide +kernel) data,
    target_memory (names := names) (by decide +kernel) lse⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_wgrad.CandidateAttention
