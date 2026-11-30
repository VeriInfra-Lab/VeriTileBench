import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.CandidateRotationSource.Part6

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 43000
set_option maxHeartbeats 25000000

namespace CandidateRotationSource
private theorem donor_layout : slice donor 186 30 ++ (slice donor 216 20 ++ (slice donor 236 25 ++ (slice donor 261 5 ++ (slice donor 266 20 ++ (slice donor 286 25))))) = slice donor 186 125 := rfl
private theorem target_layout : slice target 186 30 ++ (slice target 216 20 ++ (slice target 236 25 ++ (slice target 261 5 ++ (slice target 266 20 ++ (slice target 286 25))))) = slice target 186 125 := rfl

private theorem binding : ProgramCorrespondence names (slice donor 186 125) (slice target 186 125) :=
  donor_layout ▸ target_layout ▸ join Part1.correspondence (join Part2.correspondence (join Part3.correspondence (join Part4.correspondence (join Part5.correspondence (Part6.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 186 125) :=
  donor_layout ▸ append (Part1.bounded M) (append (Part2.bounded M) (append (Part3.bounded M) (append (Part4.bounded M) (append (Part5.bounded M) ((Part6.bounded M))))))

attribute [local irreducible] relabel in
theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 186 125) (relabel names.symm s) t) :
    Trace M limits (slice target 186 125) s (relabel names t) :=
  binding.transfer_trace M limits s t ran.ran (trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe)

#axiomsClean execute
end CandidateRotationSource

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad
