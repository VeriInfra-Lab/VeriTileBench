import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.Query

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
    ProgramCorrespondence names (slice donorBody 99 14) (slice targetBody 89 14) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 99 14) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 113 14) (slice targetBody 103 14) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 113 14) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice donorBody 127 14) (slice targetBody 117 14) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 127 14) := by
  prove_bound_transfer capacity

private theorem source3 :
    ProgramCorrespondence names (slice donorBody 141 15) (slice targetBody 131 15) := by
  prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 141 15) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 99 14 ++ (slice donorBody 113 14 ++ (slice donorBody 127 14 ++ (slice donorBody 141 15))) = slice donorBody 99 57 := rfl

private theorem new_layout :
    slice targetBody 89 14 ++ (slice targetBody 103 14 ++ (slice targetBody 117 14 ++ (slice targetBody 131 15))) = slice targetBody 89 57 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 99 57) (slice targetBody 89 57) :=
  old_layout ▸ new_layout ▸ join source0 (join source1 (join source2 (source3)))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 99 57) :=
  old_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (bounds3 M))))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 99 57) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 89 57) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.Query
