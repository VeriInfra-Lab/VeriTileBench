import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.ReferenceAttentionSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.Heads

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
    ProgramCorrespondence names (slice donorBody 205 4) (slice targetBody 195 4) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 205 4) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 209 4) (slice targetBody 199 4) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 209 4) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 205 4 ++ (slice donorBody 209 4) = slice donorBody 205 8 := rfl

private theorem new_layout :
    slice targetBody 195 4 ++ (slice targetBody 199 4) = slice targetBody 195 8 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 205 8) (slice targetBody 195 8) :=
  old_layout ▸ new_layout ▸ join source0 (source1)

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 205 8) :=
  old_layout ▸ (append (bounds0 M) (bounds1 M))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 205 8) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 195 8) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceAttentionSource.Heads
