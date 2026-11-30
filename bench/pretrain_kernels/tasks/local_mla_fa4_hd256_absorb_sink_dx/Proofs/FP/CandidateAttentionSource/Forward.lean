import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.ForwardPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.ForwardPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.ForwardPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateAttentionSource.ForwardPart4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource.Forward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem donorBody_layout :
    slice donorBody 266 17 ++ (slice donorBody 283 17 ++ (slice donorBody 300 17 ++ (slice donorBody 317 17 ++ (slice donorBody 334 17 ++ (slice donorBody 351 17 ++ (slice donorBody 368 17 ++ (slice donorBody 385 17 ++ (slice donorBody 402 17 ++ (slice donorBody 419 17 ++ (slice donorBody 436 17 ++ (slice donorBody 453 3))))))))))) = slice donorBody 266 190 := rfl

private theorem targetBody_layout :
    slice targetBody 266 17 ++ (slice targetBody 283 17 ++ (slice targetBody 300 17 ++ (slice targetBody 317 17 ++ (slice targetBody 334 17 ++ (slice targetBody 351 17 ++ (slice targetBody 368 17 ++ (slice targetBody 385 17 ++ (slice targetBody 402 17 ++ (slice targetBody 419 17 ++ (slice targetBody 436 17 ++ (slice targetBody 453 3))))))))))) = slice targetBody 266 190 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 266 190) (slice targetBody 266 190) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 binding11)))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 266 190) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (bounds11 M))))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 266 190) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 266 190) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateAttentionSource.Forward
