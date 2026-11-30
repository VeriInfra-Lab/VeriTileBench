import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ForwardData
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.GeometryAll
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Initial
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.OutputCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Angles
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.KeyCast
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.QueryProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Pack
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.FirstSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.SecondSoftmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.ThirdSoftmax
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.AttentionForward
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_varlen_dx
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities (machine)
open CandidateForwardSource (names limits slice targetBody donorBody)
noncomputable section
set_option maxRecDepth 55000
set_option maxHeartbeats 22000000
theorem execute (rest : Algebra Word) (s : State Word) (data : local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.Input s) :
    ∃ t, Trace (machine rest) limits (targetBody.take 494) s (relabel names t) ∧ ForwardData.Active t := by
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
  obtain ⟨a, prefixTrace, prepared, cos, sin⟩ := CandidatePreparation.execute rest x inputs
  obtain ⟨t, attended, active⟩ := ForwardData.execute rest a prepared cos sin
  have old := prefixTrace.concat attended
  have layout : slice donorBody 0 70 ++ (slice donorBody 75 5 ++ (slice donorBody 80 64 ++ (slice donorBody 70 5 ++ (slice donorBody 144 57 ++ (slice donorBody 201 49 ++ (slice donorBody 250 70 ++ (slice donorBody 320 18 ++ (slice donorBody 338 52 ++ (slice donorBody 394 52 ++ (slice donorBody 450 52)))))))))) =
      (slice donorBody 0 70 ++ (slice donorBody 75 5 ++ (slice donorBody 80 64 ++ (slice donorBody 70 5)))) ++ (slice donorBody 144 194 ++ ForwardData.segments) := rfl
  open CandidateForwardSource in
    have actual := transfer (machine rest) _ _ s t (join Initial.correspondence (join OutputCast.correspondence (join Angles.correspondence (join KeyCast.correspondence (join QueryProjection.correspondence (join KeyProjection.correspondence (join Rotary.correspondence (join Pack.correspondence (join FirstSoftmax.correspondence (join SecondSoftmax.correspondence ThirdSoftmax.correspondence))))))))))
      (FP.AbsorbCandidateBounds.append (Initial.bounded _) (FP.AbsorbCandidateBounds.append (OutputCast.bounded _) (FP.AbsorbCandidateBounds.append (Angles.bounded _) (FP.AbsorbCandidateBounds.append (KeyCast.bounded _) (FP.AbsorbCandidateBounds.append (QueryProjection.bounded _) (FP.AbsorbCandidateBounds.append (KeyProjection.bounded _) (FP.AbsorbCandidateBounds.append (Rotary.bounded _) (FP.AbsorbCandidateBounds.append (Pack.bounded _) (FP.AbsorbCandidateBounds.append (FirstSoftmax.bounded _) (FP.AbsorbCandidateBounds.append (SecondSoftmax.bounded _) (ThirdSoftmax.bounded _))))))))))) (pin old layout.symm)
    exact ⟨t, pin actual (by rfl), active⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.AttentionForward
