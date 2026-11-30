import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateScorePack
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateSuffixRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.CandidateGradientSource.Part7

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSuffix

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx
open local_mla_fa4_absorb_varlen_wgrad
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
open CandidateGradientSource (donor target slice former limits names join)

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 23000000

private theorem donorLayout :
    slice donor 346 201 ++ (slice donor 547 10 ++ (slice donor 557 109 ++
      (slice donor 666 109 ++ (slice donor 775 109 ++ (slice donor 884 10 ++ slice donor 894 17))))) =
      slice donor 346 565 := rfl

private theorem targetLayout :
    slice target 337 201 ++ (slice target 538 10 ++ (slice target 548 109 ++
      (slice target 657 109 ++ (slice target 766 109 ++ (slice target 875 10 ++ slice target 885 17))))) =
      slice target 337 565 := rfl

private theorem sourceBinding : ProgramCorrespondence names (slice donor 346 565) (slice target 337 565) :=
  donorLayout ▸ targetLayout ▸ join CandidateGradientSource.Part1.correspondence
    (join CandidateGradientSource.Part2.correspondence (join CandidateGradientSource.Part3.correspondence
      (join CandidateGradientSource.Part4.correspondence (join CandidateGradientSource.Part5.correspondence
        (join CandidateGradientSource.Part6.correspondence CandidateGradientSource.Part7.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 346 565) :=
  donorLayout ▸ append (CandidateGradientSource.Part1.bounded M)
    (append (CandidateGradientSource.Part2.bounded M) (append (CandidateGradientSource.Part3.bounded M)
      (append (CandidateGradientSource.Part4.bounded M) (append (CandidateGradientSource.Part5.bounded M)
        (append (CandidateGradientSource.Part6.bounded M) (CandidateGradientSource.Part7.bounded M))))))

attribute [local irreducible] local_mla_fa4_te_rope_thd_absorb_wgrad.Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (ready : CandidateScorePack.Ready s) :
    ∃ t, Trace (backend (withLog rest)) limits (slice target 337 565) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := backend (withLog rest)
  let seed := relabel names.symm s
  obtain ⟨t, ran, value⟩ := CandidateSuffixRun.execute rest seed
    (CandidateForward.move_score (p := names.symm) (by decide +kernel) ready.query)
    (CandidateForward.move_score (p := names.symm) (by decide +kernel) ready.key)
    (source_memory (names := names) rfl ready.value)
    (source_memory (names := names) rfl ready.upstream)
    (source_memory (names := names) rfl ready.normalized)
  have safe := trace M former (sourceBounds names limits) _ (bounds M) seed ran.safe
  exact ⟨relabel names t, sourceBinding.transfer_trace M limits s t ran.ran safe,
    (relabel_mem names t "out" 0).trans value⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.CandidateSuffix
