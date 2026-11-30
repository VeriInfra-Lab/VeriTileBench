import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSuffixSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSuffixSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSuffixSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSuffixSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.CandidateSuffixSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 25000000

namespace CandidateSuffixSource
private theorem donor_layout : slice donor 646 109 ++ (slice donor 755 109 ++ (slice donor 864 109 ++ (slice donor 973 10 ++ (slice donor 983 17)))) = slice donor 646 354 := rfl
private theorem target_layout : slice target 637 109 ++ (slice target 746 109 ++ (slice target 855 109 ++ (slice target 964 10 ++ (slice target 974 17)))) = slice target 637 354 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 646 354) (slice target 637 354) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (Part5.correspondence))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 646 354) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) ((Part5.bounded M)))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 646 354) (relabel names.symm s) t) :
    Trace M limits (slice target 637 354) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateSuffixSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad
