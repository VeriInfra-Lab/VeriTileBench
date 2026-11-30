import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.ReferenceGuardSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.ReferenceGuardSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_wgrad.Proofs.FP.ReferenceGuardSource.Part3

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceGuardSource
private theorem donor_layout : slice donor 80 47 ++ (slice donor 127 30 ++ (slice donor 157 38)) = slice donor 80 115 := rfl
private theorem target_layout : slice target 75 47 ++ (slice target 122 30 ++ (slice target 152 38)) = slice target 75 115 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 80 115) (slice target 75 115) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (Part3.correspondence))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 80 115) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) ((Part3.bounded M)))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 80 115) (relabel names.symm s) t) :
    Trace M limits (slice target 75 115) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceGuardSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_wgrad
