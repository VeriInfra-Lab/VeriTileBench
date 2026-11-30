import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CandidateForwardSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.SignedPositionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource.Pack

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
    ProgramCorrespondence names (slice donorBody 320 17) (slice targetBody 320 17) := by
  prove_signed_position_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 320 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 337 1) (slice targetBody 337 1) := by
  prove_signed_position_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 337 1) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 320 17 ++ (slice donorBody 337 1) = slice donorBody 320 18 := rfl

private theorem targetBody_layout :
    slice targetBody 320 17 ++ (slice targetBody 337 1) = slice targetBody 320 18 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 320 18) (slice targetBody 320 18) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 binding1)

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 320 18) :=
  donorBody_layout ▸ (append (bounds0 M) (bounds1 M))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 320 18) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 320 18) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateForwardSource.Pack
