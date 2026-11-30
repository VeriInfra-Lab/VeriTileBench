import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceFrontSource.Part9
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceFrontSource
private theorem donor_layout : slice donor 0 50 ++ (slice donor 50 30 ++ (slice donor 80 69 ++ (slice donor 149 38 ++ (slice donor 187 57 ++ (slice donor 244 28 ++ (slice donor 272 35 ++ (slice donor 307 35 ++ (slice donor 342 40)))))))) = slice donor 0 382 := rfl
private theorem target_layout : slice target 0 50 ++ (slice target 50 30 ++ (slice target 80 69 ++ (slice target 149 38 ++ (slice target 187 57 ++ (slice target 244 28 ++ (slice target 272 35 ++ (slice target 307 35 ++ (slice target 342 40)))))))) = slice target 0 382 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 0 382) (slice target 0 382) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (join Part6.correspondence (join Part7.correspondence (join Part8.correspondence (Part9.correspondence))))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 382) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) (append (Part7.bounded M) (append (Part8.bounded M) ((Part9.bounded M)))))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 382) (relabel names.symm s) t) :
    Trace M limits (slice target 0 382) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceFrontSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx
