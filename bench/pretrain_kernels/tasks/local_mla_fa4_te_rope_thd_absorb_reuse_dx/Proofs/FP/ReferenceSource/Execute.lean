import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceSource.Part7

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 26000000

namespace ReferenceSource
private theorem donor_layout : slice donor 0 80 ++ (slice donor 80 121 ++ (slice donor 201 110 ++ (slice donor 311 113 ++ (slice donor 424 100 ++ (slice donor 524 100 ++ (slice donor 624 153)))))) = slice donor 0 777 := rfl
private theorem target_layout : slice target 0 80 ++ (slice target 80 121 ++ (slice target 201 110 ++ (slice target 311 113 ++ (slice target 424 100 ++ (slice target 524 100 ++ (slice target 624 153)))))) = slice target 0 777 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 0 777) (slice target 0 777) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (join Part6.correspondence (Part7.correspondence))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 777) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) ((Part7.bounded M)))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 777) (relabel names.symm s) t) :
    Trace M limits (slice target 0 777) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx
