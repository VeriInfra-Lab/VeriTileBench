import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePackedSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidatePackedSource.Part2

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 18000000

namespace CandidatePackedSource
private theorem donor_layout : slice donor 336 5 ++ (slice donor 341 5) = slice donor 336 10 := rfl
private theorem target_layout : slice target 328 5 ++ (slice target 333 5) = slice target 328 10 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 336 10) (slice target 328 10) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (Part2.correspondence)

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 336 10) :=
  donor_layout ▸ append (Part1.bounded M) ((Part2.bounded M))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 336 10) (relabel names.symm s) t) :
    Trace M limits (slice target 328 10) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidatePackedSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad
