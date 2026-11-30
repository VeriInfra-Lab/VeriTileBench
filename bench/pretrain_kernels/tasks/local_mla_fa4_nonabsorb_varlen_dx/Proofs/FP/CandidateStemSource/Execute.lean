import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateStemSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateStemSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateStemSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateStemSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateStemSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateStemSource
private theorem donor_layout : slice donor 0 50 ++ (slice donor 50 30 ++ (slice donor 80 64 ++ (slice donor 144 57 ++ (slice donor 201 49)))) = slice donor 0 250 := rfl
private theorem target_layout : slice target 0 50 ++ (slice target 50 30 ++ (slice target 80 64 ++ (slice target 144 57 ++ (slice target 201 49)))) = slice target 0 250 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 0 250) (slice target 0 250) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (Part5.correspondence))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 0 250) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) ((Part5.bounded M)))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 0 250) (relabel names.symm s) t) :
    Trace M limits (slice target 0 250) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateStemSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
