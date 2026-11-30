import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateProjections
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateBackwardSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateBackwardSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateBackwardSource.Join
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateBackward

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateBackward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_dx.CandidateScores (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateBackwardSource (slice donorBody targetBody limits former names join transfer)

noncomputable section
set_option maxRecDepth 28500
set_option maxHeartbeats 13500000

structure Joined (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_8" 393216 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_9" 393216 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vcat_10" 262144 (fun _ => bf plus16)

private theorem donor_layout :
    slice donorBody 488 123 ++ (slice donorBody 611 123 ++ slice donorBody 734 15) =
      slice donorBody 488 261 := rfl

private theorem target_layout :
    slice targetBody 518 123 ++ (slice targetBody 641 123 ++ slice targetBody 764 15) =
      slice targetBody 518 261 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (input : CandidateProjections.Ready s) (heads : CandidateAttention.HeadOutput s)
    (logs : CandidateAttention.LogSumExp s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 518 261) s t ∧ Joined t := by
  let M := backend rest
  obtain ⟨t, ran, words⟩ := local_mla_fa4_absorb_reuse_dx.CandidateBackward.execute rest (relabel names.symm s)
    ⟨source_memory (names := names) rfl input.query, source_memory (names := names) rfl input.key,
      source_memory (names := names) (by decide +kernel) input.upstream,
      source_memory (names := names) (by decide +kernel) input.value⟩
    (source_memory (names := names) (by decide +kernel) heads)
    (source_memory (names := names) rfl logs)
  have binding : ProgramCorrespondence names (slice donorBody 488 261) (slice targetBody 518 261) := by
    rw [← donor_layout, ← target_layout]
    exact join CandidateBackwardSource.First.correspondence
      (join CandidateBackwardSource.Second.correspondence CandidateBackwardSource.Join.correspondence)
  have capacities : Transfers M former (sourceBounds names limits) (slice donorBody 488 261) := by
    rw [← donor_layout]
    exact append (CandidateBackwardSource.First.bounded M)
      (append (CandidateBackwardSource.Second.bounded M) (CandidateBackwardSource.Join.bounded M))
  exact ⟨relabel names t, transfer M _ _ s t binding capacities ran,
    ⟨target_memory (names := names) rfl words.query, target_memory (names := names) rfl words.key,
      target_memory (names := names) rfl words.value⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateBackward
