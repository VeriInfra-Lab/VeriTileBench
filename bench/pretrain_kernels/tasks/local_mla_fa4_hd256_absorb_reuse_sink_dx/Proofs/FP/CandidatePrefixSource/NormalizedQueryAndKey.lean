import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.NormalizedQueryAndKeyPart1
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.NormalizedQueryAndKeyPart2
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.NormalizedQueryAndKeyPart3
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.NormalizedQueryAndKeyPart4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidatePrefixSource.NormalizedQueryAndKey

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidatePrefixSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem donorBody_layout :
    slice donorBody 80 17 ++ (slice donorBody 97 17 ++ (slice donorBody 114 17 ++ (slice donorBody 131 17 ++ (slice donorBody 148 17 ++ (slice donorBody 165 17 ++ (slice donorBody 182 17 ++ (slice donorBody 199 17 ++ (slice donorBody 216 17 ++ (slice donorBody 233 17 ++ (slice donorBody 250 6)))))))))) = slice donorBody 80 176 := rfl

private theorem targetBody_layout :
    slice targetBody 90 17 ++ (slice targetBody 107 17 ++ (slice targetBody 124 17 ++ (slice targetBody 141 17 ++ (slice targetBody 158 17 ++ (slice targetBody 175 17 ++ (slice targetBody 192 17 ++ (slice targetBody 209 17 ++ (slice targetBody 226 17 ++ (slice targetBody 243 17 ++ (slice targetBody 260 6)))))))))) = slice targetBody 90 176 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 80 176) (slice targetBody 90 176) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 (join binding3 (join binding4 (join binding5 (join binding6 (join binding7 (join binding8 (join binding9 binding10))))))))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 80 176) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (append (bounds4 M) (append (bounds5 M) (append (bounds6 M) (append (bounds7 M) (append (bounds8 M) (append (bounds9 M) (bounds10 M)))))))))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 80 176) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 90 176) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.CandidatePrefixSource.NormalizedQueryAndKey
