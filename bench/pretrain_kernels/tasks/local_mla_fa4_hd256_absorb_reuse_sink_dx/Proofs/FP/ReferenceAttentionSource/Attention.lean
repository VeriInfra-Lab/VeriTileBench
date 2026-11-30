import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.AttentionPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.AttentionPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.AttentionPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.AttentionPart4
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.AttentionPart5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Attention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem donorBody_layout :
    slice donorBody 99 17 ++ (slice donorBody 116 17 ++ (slice donorBody 133 17 ++ (slice donorBody 150 17 ++ (slice donorBody 167 17 ++ (slice donorBody 184 17 ++ (slice donorBody 201 17 ++ (slice donorBody 218 17 ++ (slice donorBody 235 17 ++ (slice donorBody 252 17 ++ (slice donorBody 269 17 ++ (slice donorBody 286 17 ++ (slice donorBody 303 4)))))))))))) = slice donorBody 99 208 := rfl

private theorem targetBody_layout :
    slice targetBody 99 17 ++ (slice targetBody 116 17 ++ (slice targetBody 133 17 ++ (slice targetBody 150 17 ++ (slice targetBody 167 17 ++ (slice targetBody 184 17 ++ (slice targetBody 201 17 ++ (slice targetBody 218 17 ++ (slice targetBody 235 17 ++ (slice targetBody 252 17 ++ (slice targetBody 269 17 ++ (slice targetBody 286 17 ++ (slice targetBody 303 4)))))))))))) = slice targetBody 99 208 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 99 208) (slice targetBody 99 208) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 (join binding10 (join binding11 binding12))))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 99 208) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (append (bounds10 M) (append (bounds11 M) (bounds12 M)))))))))))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 99 208) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 99 208) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Attention
