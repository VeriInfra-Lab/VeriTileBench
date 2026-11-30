import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Part8

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateSegmentSource
private theorem donor_layout : slice donor 338 52 ++ (slice donor 390 52 ++ (slice donor 442 52 ++ (slice donor 494 8 ++ (slice donor 502 66 ++ (slice donor 568 81 ++ (slice donor 649 81 ++ (slice donor 730 24))))))) = slice donor 338 416 := rfl
private theorem target_layout : slice target 329 52 ++ (slice target 381 52 ++ (slice target 433 52 ++ (slice target 485 8 ++ (slice target 493 66 ++ (slice target 559 81 ++ (slice target 640 81 ++ (slice target 721 24))))))) = slice target 329 416 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 338 416) (slice target 329 416) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (join Part6.correspondence (join Part7.correspondence (Part8.correspondence)))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 338 416) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) (append (Part7.bounded M) ((Part8.bounded M))))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 338 416) (relabel names.symm s) t) :
    Trace M limits (slice target 329 416) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateSegmentSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx
