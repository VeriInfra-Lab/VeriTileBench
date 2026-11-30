import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.CandidateReverseSource.Part9

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateReverseSource
private theorem donor_layout : slice donor 274 20 ++ (slice donor 294 26 ++ (slice donor 320 16 ++ (slice donor 336 52 ++ (slice donor 388 8 ++ (slice donor 396 37 ++ (slice donor 433 15 ++ (slice donor 448 37 ++ (slice donor 485 42)))))))) = slice donor 274 253 := rfl
private theorem target_layout : slice target 319 20 ++ (slice target 339 26 ++ (slice target 365 16 ++ (slice target 381 52 ++ (slice target 433 8 ++ (slice target 441 37 ++ (slice target 478 15 ++ (slice target 493 37 ++ (slice target 530 42)))))))) = slice target 319 253 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 274 253) (slice target 319 253) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (join Part6.correspondence (join Part7.correspondence (join Part8.correspondence (Part9.correspondence))))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 274 253) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) (append (Part7.bounded M) (append (Part8.bounded M) ((Part9.bounded M)))))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 274 253) (relabel names.symm s) t) :
    Trace M limits (slice target 319 253) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateReverseSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad
