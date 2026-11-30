import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.Scores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
attribute [local irreducible] Transfers

private theorem source0 :
    ProgramCorrespondence names (slice donorBody 283 8) (slice targetBody 273 8) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 283 8) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 291 8) (slice targetBody 281 8) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 291 8) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice donorBody 299 8) (slice targetBody 289 8) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 299 8) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 283 8 ++ (slice donorBody 291 8 ++ (slice donorBody 299 8)) = slice donorBody 283 24 := rfl

private theorem new_layout :
    slice targetBody 273 8 ++ (slice targetBody 281 8 ++ (slice targetBody 289 8)) = slice targetBody 273 24 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 283 24) (slice targetBody 273 24) :=
  old_layout ▸ new_layout ▸ join source0 (join source1 (source2))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 283 24) :=
  old_layout ▸ (append (bounds0 M) (append (bounds1 M) (bounds2 M)))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 283 24) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 273 24) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.Scores
