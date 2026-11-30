import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource.Projection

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
    ProgramCorrespondence names (slice donorBody 266 8) (slice targetBody 256 8) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 266 8) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 274 4) (slice targetBody 264 4) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 274 4) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice donorBody 278 4) (slice targetBody 268 4) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 278 4) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 266 8 ++ (slice donorBody 274 4 ++ (slice donorBody 278 4)) = slice donorBody 266 16 := rfl

private theorem new_layout :
    slice targetBody 256 8 ++ (slice targetBody 264 4 ++ (slice targetBody 268 4)) = slice targetBody 256 16 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 266 16) (slice targetBody 256 16) :=
  old_layout ▸ new_layout ▸ join source0 (join source1 (source2))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 266 16) :=
  old_layout ▸ (append (bounds0 M) (append (bounds1 M) (bounds2 M)))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 266 16) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 256 16) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

attribute [local irreducible] relabel Kernels.candidate in
theorem gradient (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 266 8) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 256 8) s (relabel names t) :=
  transfer M _ _ s t source0 (bounds0 M) old

attribute [local irreducible] relabel Kernels.candidate in
theorem key (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 274 4) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 264 4) s (relabel names t) :=
  transfer M _ _ s t source1 (bounds1 M) old

attribute [local irreducible] relabel Kernels.candidate in
theorem value (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 278 4) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 268 4) s (relabel names t) :=
  transfer M _ _ s t source2 (bounds2 M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateFrontSource.Projection
