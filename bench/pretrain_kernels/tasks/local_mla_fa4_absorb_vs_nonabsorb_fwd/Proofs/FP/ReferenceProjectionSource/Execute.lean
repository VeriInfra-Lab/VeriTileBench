import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.ReferenceProjectionSource.Part3

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceProjectionSource
private theorem donor_layout : slice donor 89 57 ++ (slice donor 146 8 ++ (slice donor 154 41)) = slice donor 89 106 := rfl
private theorem target_layout : slice target 80 57 ++ (slice target 137 8 ++ (slice target 145 41)) = slice target 80 106 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 89 106) (slice target 80 106) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (Part3.correspondence))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 89 106) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) ((Part3.bounded M)))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 89 106) (relabel names.symm s) t) :
    Trace M limits (slice target 80 106) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceProjectionSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd
