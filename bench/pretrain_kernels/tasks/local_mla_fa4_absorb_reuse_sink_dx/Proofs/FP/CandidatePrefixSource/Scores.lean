import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidatePrefixSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidatePrefixSource.Scores

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidatePrefixSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 266 17) (slice targetBody 266 17) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 266 17) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donorBody 283 17) (slice targetBody 283 17) := by
  prove_gradient_correspondence

private theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 283 17) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donorBody 300 17) (slice targetBody 300 17) := by
  prove_gradient_correspondence

private theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 300 17) := by
  prove_bound_transfer capacity

private theorem binding3 :
    ProgramCorrespondence names (slice donorBody 317 12) (slice targetBody 317 12) := by
  prove_gradient_correspondence

private theorem bounds3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 317 12) := by
  prove_bound_transfer capacity

private theorem donorBody_layout :
    slice donorBody 266 17 ++ (slice donorBody 283 17 ++ (slice donorBody 300 17 ++ (slice donorBody 317 12))) = slice donorBody 266 63 := rfl

private theorem targetBody_layout :
    slice targetBody 266 17 ++ (slice targetBody 283 17 ++ (slice targetBody 300 17 ++ (slice targetBody 317 12))) = slice targetBody 266 63 := rfl

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 266 63) (slice targetBody 266 63) :=
  donorBody_layout ▸ targetBody_layout ▸ (join binding0 (join binding1 (join binding2 binding3)))

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 266 63) :=
  donorBody_layout ▸ (append (bounds0 M) (append (bounds1 M) (append (bounds2 M) (bounds3 M))))

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 266 63) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 266 63) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidatePrefixSource.Scores
