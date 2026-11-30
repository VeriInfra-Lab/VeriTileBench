import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRmsSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRmsSource.Part2

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

namespace ReferenceRmsSource
private theorem donor_layout : slice donor 597 35 ++ (slice donor 632 41) = slice donor 597 76 := rfl
private theorem target_layout : slice target 584 35 ++ (slice target 619 41) = slice target 584 76 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 597 76) (slice target 584 76) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (Part2.correspondence)

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 597 76) :=
  donor_layout ▸ append (Part1.bounded M) ((Part2.bounded M))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 597 76) (relabel names.symm s) t) :
    Trace M limits (slice target 584 76) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end ReferenceRmsSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx
