import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateForwardSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 25000000

namespace CandidateForwardSource
private theorem donor_layout : slice donor 320 4 ++ (slice donor 324 94 ++ (slice donor 418 94 ++ (slice donor 512 94 ++ (slice donor 606 14)))) = slice donor 320 300 := rfl
private theorem target_layout : slice target 311 4 ++ (slice target 315 94 ++ (slice target 409 94 ++ (slice target 503 94 ++ (slice target 597 14)))) = slice target 311 300 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 320 300) (slice target 311 300) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (Part5.correspondence))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 320 300) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) ((Part5.bounded M)))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 320 300) (relabel names.symm s) t) :
    Trace M limits (slice target 311 300) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateForwardSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad
