import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.OutputCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.Angles
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.CausalMask
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.KeyCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.ProjectHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.Pack
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceForwardSource.Scores
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceScores
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities (machine)
open ReferenceForwardSource (names limits slice targetBody donorBody)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 22000000

theorem execute (rest : Algebra Word) (s : State Word) (data : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Input s) :
    ∃ t, Trace (machine rest) limits (targetBody.take 406) s t ∧ MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  let x := relabel names.symm s
  have inputs : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Input x :=
    ⟨source_memory (names := names) (by decide +kernel) data.tokens,
      source_memory (names := names) (by decide +kernel) data.queryProjection,
      source_memory (names := names) (by decide +kernel) data.queryBias,
      source_memory (names := names) (by decide +kernel) data.queryHeads,
      source_memory (names := names) (by decide +kernel) data.keyProjection,
      source_memory (names := names) (by decide +kernel) data.keyBias,
      source_memory (names := names) (by decide +kernel) data.keyHeads,
      source_memory (names := names) (by decide +kernel) data.outputWeights⟩
  obtain ⟨a, front, prepared, cos, sin, mask⟩ := ReferencePreparation.execute rest x inputs
  obtain ⟨t, attention, words⟩ := local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities.afterPreparation rest a prepared cos sin mask
  have run := front.concat attention
  have code : slice donorBody 0 70 ++ (slice donorBody 75 5 ++ (slice donorBody 80 64 ++ (slice donorBody 144 38 ++ (slice donorBody 70 5 ++ (slice donorBody 182 57 ++ (slice donorBody 239 49 ++ (slice donorBody 288 8 ++ (slice donorBody 296 70 ++ (slice donorBody 366 10 ++ (slice donorBody 376 30)))))))))) =
      (slice donorBody 0 70 ++ (slice donorBody 75 5 ++ (slice donorBody 80 64 ++ (slice donorBody 144 38 ++ (slice donorBody 70 5))))) ++ slice donorBody 182 224 := rfl
  open ReferenceForwardSource in
    have actual := transfer (machine rest) _ _ s t (join Initial.correspondence (join OutputCast.correspondence (join Angles.correspondence (join CausalMask.correspondence (join KeyCast.correspondence (join QueryProjection.correspondence (join KeyProjection.correspondence (join ProjectHeads.correspondence (join Rotary.correspondence (join Pack.correspondence Scores.correspondence))))))))))
      (FP.AbsorbCandidateBounds.append (Initial.bounded _) (FP.AbsorbCandidateBounds.append (OutputCast.bounded _) (FP.AbsorbCandidateBounds.append (Angles.bounded _) (FP.AbsorbCandidateBounds.append (CausalMask.bounded _) (FP.AbsorbCandidateBounds.append (KeyCast.bounded _) (FP.AbsorbCandidateBounds.append (QueryProjection.bounded _) (FP.AbsorbCandidateBounds.append (KeyProjection.bounded _) (FP.AbsorbCandidateBounds.append (ProjectHeads.bounded _) (FP.AbsorbCandidateBounds.append (Rotary.bounded _) (FP.AbsorbCandidateBounds.append (Pack.bounded _) (Scores.bounded _))))))))))) (pin run code.symm)
    exact ⟨_, pin actual (by rfl), target_memory (names := names) (by decide +kernel) words⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceScores
