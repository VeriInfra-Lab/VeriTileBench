import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.CandidateAnglesSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 19500000

namespace CandidateAnglesSource
private theorem donor_layout : slice donor 186 30 ++ (slice donor 216 20 ++ (slice donor 236 25 ++ (slice donor 261 5 ++ (slice donor 266 20)))) = slice donor 186 100 := rfl
private theorem target_layout : slice target 186 30 ++ (slice target 216 20 ++ (slice target 236 25 ++ (slice target 261 5 ++ (slice target 266 20)))) = slice target 186 100 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 186 100) (slice target 186 100) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (Part5.correspondence))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 186 100) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) ((Part5.bounded M)))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 186 100) (relabel names.symm s) t) :
    Trace M limits (slice target 186 100) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateAnglesSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad
