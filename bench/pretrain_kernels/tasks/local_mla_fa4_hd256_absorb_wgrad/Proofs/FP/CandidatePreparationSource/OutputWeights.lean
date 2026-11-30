import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidatePreparationSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparationSource.OutputWeights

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
    ProgramCorrespondence names (slice donorBody 70 5) (slice targetBody 70 5) := by
  prove_reduction_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 70 5) := by
  prove_bound_transfer capacity


private theorem old_layout :
    slice donorBody 70 5 = slice donorBody 70 5 := rfl

private theorem new_layout :
    slice targetBody 70 5 = slice targetBody 70 5 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 70 5) (slice targetBody 70 5) :=
  old_layout ▸ new_layout ▸ source0

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 70 5) :=
  old_layout ▸ (bounds0 M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 70 5) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 70 5) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidatePreparationSource.OutputWeights
