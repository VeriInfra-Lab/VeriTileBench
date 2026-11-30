import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateBackwardSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateBackwardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateBackwardSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateBackwardSource.Part4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 26000000

namespace CandidateBackwardSource
private theorem donor_layout : slice donor 646 123 ++ (slice donor 769 123 ++ (slice donor 892 123 ++ (slice donor 1015 15))) = slice donor 646 384 := rfl
private theorem target_layout : slice target 637 123 ++ (slice target 760 123 ++ (slice target 883 123 ++ (slice target 1006 15))) = slice target 637 384 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 646 384) (slice target 637 384) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (Part4.correspondence)))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 646 384) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) ((Part4.bounded M))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 646 384) (relabel names.symm s) t) :
    Trace M limits (slice target 637 384) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateBackwardSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx
