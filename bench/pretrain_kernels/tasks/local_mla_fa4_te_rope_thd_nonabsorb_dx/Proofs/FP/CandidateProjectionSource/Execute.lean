import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateProjectionSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateProjectionSource.Part2

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace CandidateProjectionSource
private theorem donor_layout : slice donor 144 57 ++ (slice donor 201 49) = slice donor 144 106 := rfl
private theorem target_layout : slice target 80 57 ++ (slice target 137 49) = slice target 80 106 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 144 106) (slice target 80 106) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (Part2.correspondence)

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 144 106) :=
  donor_layout ▸ append (Part1.bounded M) ((Part2.bounded M))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 144 106) (relabel names.symm s) t) :
    Trace M limits (slice target 80 106) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateProjectionSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx
