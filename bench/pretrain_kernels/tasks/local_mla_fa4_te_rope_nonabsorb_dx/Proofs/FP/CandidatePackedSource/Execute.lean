import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part6
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part7
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part8
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePackedSource.Part9
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidatePackedSource
private theorem donor_layout : slice donor 0 50 ++ (slice donor 50 30 ++ (slice donor 80 57 ++ (slice donor 137 49 ++ (slice donor 186 25 ++ (slice donor 211 45 ++ (slice donor 256 45 ++ (slice donor 301 8 ++ (slice donor 309 10)))))))) = slice donor 0 319 := rfl
private theorem target_layout : slice target 0 50 ++ (slice target 50 30 ++ (slice target 80 57 ++ (slice target 137 49 ++ (slice target 186 25 ++ (slice target 211 45 ++ (slice target 256 45 ++ (slice target 301 8 ++ (slice target 309 10)))))))) = slice target 0 319 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 0 319) (slice target 0 319) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (join Part6.correspondence (join Part7.correspondence (join Part8.correspondence (Part9.correspondence))))))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 319) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) (append (Part6.bounded M) (append (Part7.bounded M) (append (Part8.bounded M) ((Part9.bounded M)))))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 319) (relabel names.symm s) t) :
    Trace M limits (slice target 0 319) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidatePackedSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx
