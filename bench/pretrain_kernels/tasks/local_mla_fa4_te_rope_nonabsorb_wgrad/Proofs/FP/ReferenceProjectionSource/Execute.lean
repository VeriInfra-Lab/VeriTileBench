import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.ReferenceProjectionSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceProjectionSource
private theorem donor_layout : slice donor 158 57 ++ (slice donor 215 57 ++ (slice donor 272 70 ++ (slice donor 342 14 ++ (slice donor 356 26)))) = slice donor 158 224 := rfl
private theorem target_layout : slice target 158 57 ++ (slice target 215 57 ++ (slice target 272 70 ++ (slice target 342 14 ++ (slice target 356 26)))) = slice target 158 224 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 158 224) (slice target 158 224) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (Part5.correspondence))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 158 224) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) ((Part5.bounded M)))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 158 224) (relabel names.symm s) t) :
    Trace M limits (slice target 158 224) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceProjectionSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad
