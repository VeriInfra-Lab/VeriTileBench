import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceAttentionSource.Part6

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceAttentionSource
private theorem donor_layout : slice donor 182 57 ++ (slice donor 239 49 ++ (slice donor 288 8 ++ (slice donor 296 35 ++ (slice donor 331 35 ++ (slice donor 366 45))))) = slice donor 182 229 := rfl
private theorem target_layout : slice target 182 57 ++ (slice target 239 49 ++ (slice target 288 8 ++ (slice target 296 35 ++ (slice target 331 35 ++ (slice target 366 45))))) = slice target 182 229 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 182 229) (slice target 182 229) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (Part6.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 182 229) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) ((Part6.bounded M))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 182 229) (relabel names.symm s) t) :
    Trace M limits (slice target 182 229) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceAttentionSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
