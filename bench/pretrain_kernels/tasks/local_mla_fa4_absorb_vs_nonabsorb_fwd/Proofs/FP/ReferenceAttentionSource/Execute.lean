import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceAttentionSource.Part6
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceAttentionSource
private theorem donor_layout : slice donor 264 20 ++ (slice donor 284 22 ++ (slice donor 306 20 ++ (slice donor 326 14 ++ (slice donor 340 42 ++ (slice donor 382 21))))) = slice donor 264 139 := rfl
private theorem target_layout : slice target 264 20 ++ (slice target 284 22 ++ (slice target 306 20 ++ (slice target 326 14 ++ (slice target 340 42 ++ (slice target 382 21))))) = slice target 264 139 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 264 139) (slice target 264 139) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (Part6.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 264 139) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) ((Part6.bounded M))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 264 139) (relabel names.symm s) t) :
    Trace M limits (slice target 264 139) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceAttentionSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd
