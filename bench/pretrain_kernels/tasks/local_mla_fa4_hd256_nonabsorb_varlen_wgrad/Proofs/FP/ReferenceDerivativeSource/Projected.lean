import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceDerivativeSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceDerivativeSource.Projected

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceDerivativeSource

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 411 17) (slice targetBody 411 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 411 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 428 4) (slice targetBody 428 4) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 428 4) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 411 17 ++ (slice donorBody 428 4) = slice donorBody 411 21 := rfl

private theorem targetBody_layout :
    slice targetBody 411 17 ++ (slice targetBody 428 4) = slice targetBody 411 21 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 411 21) (slice targetBody 411 21) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 binding1)

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 411 21) :=
  donorBody_layout ▸ (append (bounds0 M) (bounds1 M))

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 411 21) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 411 21) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceDerivativeSource.Projected
