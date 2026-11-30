import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource.KeyRotation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
attribute [local irreducible] Transfers

private theorem source0 :
    ProgramCorrespondence names (slice donorBody 231 9) (slice targetBody 221 9) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 231 9) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 240 10) (slice targetBody 230 10) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 240 10) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice donorBody 250 9) (slice targetBody 240 9) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 250 9) := by
  prove_bound_transfer capacity

private theorem source3 :
    ProgramCorrespondence names (slice donorBody 259 7) (slice targetBody 249 7) := by
  prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 259 7) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 231 9 ++ (slice donorBody 240 10 ++ (slice donorBody 250 9 ++ (slice donorBody 259 7))) = slice donorBody 231 35 := rfl

private theorem new_layout :
    slice targetBody 221 9 ++ (slice targetBody 230 10 ++ (slice targetBody 240 9 ++ (slice targetBody 249 7))) = slice targetBody 221 35 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 231 35) (slice targetBody 221 35) :=
  old_layout ▸ new_layout ▸ join source0 (join source1 (join source2 (source3)))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 231 35) :=
  old_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (bounds3 M))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 231 35) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 221 35) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource.KeyRotation
