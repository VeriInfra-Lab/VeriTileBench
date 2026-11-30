import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateUpstreamSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateUpstreamSource.Block

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateUpstreamSource

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

private theorem binding0 :
    ProgramCorrespondence names (slice donorBody 494 8) (slice targetBody 494 8) := by
  prove_gradient_correspondence

private theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 494 8) := by
  prove_bound_transfer capacity

theorem correspondence :
    ProgramCorrespondence names (slice donorBody 494 8) (slice targetBody 494 8) :=
  binding0

theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 494 8) :=
  (bounds0 M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donorBody 494 8) (relabel names.symm s) t) :
    Trace M limits (slice targetBody 494 8) s (relabel names t) :=
  transfer M _ _ s t correspondence (bounded M) old

#axiomsClean transport
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.CandidateUpstreamSource.Block
