import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePreparationSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePreparationSource.ScorePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePreparationSource

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000
attribute [local irreducible] Transfers

theorem binding0 :
    ProgramCorrespondence names (slice donorBody 90 17) (slice targetBody 90 17) := by
  prove_reduction_correspondence

theorem bounds0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 90 17) := by
  prove_bound_transfer capacity

theorem binding1 :
    ProgramCorrespondence names (slice donorBody 107 17) (slice targetBody 107 17) := by
  prove_reduction_correspondence

theorem bounds1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 107 17) := by
  prove_bound_transfer capacity

theorem binding2 :
    ProgramCorrespondence names (slice donorBody 124 17) (slice targetBody 124 17) := by
  prove_reduction_correspondence

theorem bounds2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 124 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePreparationSource.ScorePreparation
