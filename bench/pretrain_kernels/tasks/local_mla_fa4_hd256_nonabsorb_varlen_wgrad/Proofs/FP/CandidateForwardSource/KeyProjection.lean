import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource.KeyProjection

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 201 17) (slice targetBody 201 17) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 201 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 218 17) (slice targetBody 218 17) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 218 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 235 15) (slice targetBody 235 15) := by
  prove_signed_position_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 235 15) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 201 17 ++ (slice donorBody 218 17 ++ (slice donorBody 235 15)) = slice donorBody 201 49 := rfl

private theorem targetBody_layout :
    slice targetBody 201 17 ++ (slice targetBody 218 17 ++ (slice targetBody 235 15)) = slice targetBody 201 49 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 201 49) (slice targetBody 201 49) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 binding2))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 201 49) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (bounds2 M)))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 201 49) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 201 49) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource.KeyProjection
