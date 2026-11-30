import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidatePreparationSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparationSource.Inputs

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparationSource

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
attribute [local irreducible] Transfers

private theorem source0 :
    ProgramCorrespondence names (slice donorBody 0 15) (slice targetBody 0 15) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 15) := by
  prove_bound_transfer capacity

private theorem source1 :
    ProgramCorrespondence names (slice donorBody 15 15) (slice targetBody 15 15) := by
  prove_reduction_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 15 15) := by
  prove_bound_transfer capacity

private theorem source2 :
    ProgramCorrespondence names (slice donorBody 30 15) (slice targetBody 30 15) := by
  prove_reduction_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 30 15) := by
  prove_bound_transfer capacity

private theorem source3 :
    ProgramCorrespondence names (slice donorBody 45 15) (slice targetBody 45 15) := by
  prove_reduction_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 45 15) := by
  prove_bound_transfer capacity

private theorem source4 :
    ProgramCorrespondence names (slice donorBody 60 10) (slice targetBody 60 10) := by
  prove_reduction_correspondence

private theorem bounds4 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 60 10) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 0 15 ++ (slice donorBody 15 15 ++ (slice donorBody 30 15 ++ (slice donorBody 45 15 ++ (slice donorBody 60 10)))) = slice donorBody 0 70 := rfl

private theorem new_layout :
    slice targetBody 0 15 ++ (slice targetBody 15 15 ++ (slice targetBody 30 15 ++ (slice targetBody 45 15 ++ (slice targetBody 60 10)))) = slice targetBody 0 70 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 0 70) (slice targetBody 0 70) :=
  old_layout ▸ new_layout ▸ join source0 (join source1 (join source2 (join source3 (source4))))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 0 70) :=
  old_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (append (bounds3 M) (bounds4 M)))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 0 70) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 0 70) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparationSource.Inputs
