import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateRotationSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.Query

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 309 17) (slice targetBody 250 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 309 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 326 17) (slice targetBody 267 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 326 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 343 1) (slice targetBody 284 1) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 343 1) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 309 17 ++ (slice donorBody 326 17 ++ (slice donorBody 343 1)) = slice donorBody 309 35 := rfl

private theorem targetBody_layout :
    slice targetBody 250 17 ++ (slice targetBody 267 17 ++ (slice targetBody 284 1)) = slice targetBody 250 35 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 309 35) (slice targetBody 250 35) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 binding2))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 309 35) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (bounds2 M)))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 309 35) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 250 35) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateRotationSource.Query
