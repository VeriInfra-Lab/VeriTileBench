import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Part4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateForwardSource
private theorem donor_layout : slice donor 338 52 ++ (slice donor 390 52 ++ (slice donor 442 52 ++ (slice donor 494 8))) = slice donor 338 164 := rfl
private theorem target_layout : slice target 338 52 ++ (slice target 390 52 ++ (slice target 442 52 ++ (slice target 494 8))) = slice target 338 164 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 338 164) (slice target 338 164) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (Part4.correspondence)))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 338 164) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) ((Part4.bounded M))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 338 164) (relabel names.symm s) t) :
    Trace M limits (slice target 338 164) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateForwardSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
