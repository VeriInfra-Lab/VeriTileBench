import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRotarySource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRotarySource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRotarySource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRotarySource.Part4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceRotarySource
private theorem donor_layout : slice donor 456 4 ++ (slice donor 460 52 ++ (slice donor 512 54 ++ (slice donor 566 10))) = slice donor 456 120 := rfl
private theorem target_layout : slice target 456 4 ++ (slice target 460 52 ++ (slice target 512 54 ++ (slice target 566 10))) = slice target 456 120 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 456 120) (slice target 456 120) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (Part4.correspondence)))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 456 120) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) ((Part4.bounded M))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 456 120) (relabel names.symm s) t) :
    Trace M limits (slice target 456 120) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceRotarySource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
