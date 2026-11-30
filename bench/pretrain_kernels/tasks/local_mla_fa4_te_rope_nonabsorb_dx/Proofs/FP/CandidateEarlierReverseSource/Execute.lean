import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierReverseSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierReverseSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierReverseSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateEarlierReverseSource.Part4
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateEarlierReverseSource
private theorem donor_layout : slice donor 438 4 ++ (slice donor 442 4 ++ (slice donor 446 25 ++ (slice donor 471 4))) = slice donor 438 37 := rfl
private theorem target_layout : slice target 497 4 ++ (slice target 501 4 ++ (slice target 505 25 ++ (slice target 530 4))) = slice target 497 37 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 438 37) (slice target 497 37) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (Part4.correspondence)))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 438 37) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) ((Part4.bounded M))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 438 37) (relabel names.symm s) t) :
    Trace M limits (slice target 497 37) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateEarlierReverseSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx
