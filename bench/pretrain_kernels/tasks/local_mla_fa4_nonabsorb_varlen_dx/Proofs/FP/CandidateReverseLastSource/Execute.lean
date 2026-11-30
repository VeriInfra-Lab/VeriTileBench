import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateReverseLastSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateReverseLastSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateReverseLastSource.Part3

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateReverseLastSource
private theorem donor_layout : slice donor 502 13 ++ (slice donor 515 20 ++ (slice donor 535 4)) = slice donor 502 37 := rfl
private theorem target_layout : slice target 502 13 ++ (slice target 515 20 ++ (slice target 535 4)) = slice target 502 37 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 502 37) (slice target 502 37) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (Part3.correspondence))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 502 37) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) ((Part3.bounded M)))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 502 37) (relabel names.symm s) t) :
    Trace M limits (slice target 502 37) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateReverseLastSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
