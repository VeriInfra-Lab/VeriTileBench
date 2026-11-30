import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Part8

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 23000000

open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

namespace CandidateAdjointSource
private theorem donor_layout : slice donor 346 67 ++ (slice donor 413 67 ++ (slice donor 480 67 ++ (slice donor 547 10 ++ (slice donor 557 123 ++ (slice donor 680 123 ++ (slice donor 803 123 ++ (slice donor 926 15))))))) = slice donor 346 595 := rfl
private theorem target_layout : slice target 337 67 ++ (slice target 404 67 ++ (slice target 471 67 ++ (slice target 538 10 ++ (slice target 548 123 ++ (slice target 671 123 ++ (slice target 794 123 ++ (slice target 917 15))))))) = slice target 337 595 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 346 595) (slice target 337 595) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (join Part6.correspondence (join Part7.correspondence (Part8.correspondence)))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 346 595) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) (append (Part7.bounded M) ((Part8.bounded M))))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 346 595) (relabel names.symm s) t) :
    Trace M limits (slice target 337 595) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateAdjointSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx
