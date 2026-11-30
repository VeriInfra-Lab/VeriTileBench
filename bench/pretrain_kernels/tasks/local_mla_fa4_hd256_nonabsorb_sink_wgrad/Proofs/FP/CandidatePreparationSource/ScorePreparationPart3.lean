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

theorem binding6 :
    ProgramCorrespondence names (slice donorBody 192 17) (slice targetBody 192 17) := by
  prove_reduction_correspondence

theorem bounds6 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 192 17) := by
  prove_bound_transfer capacity

theorem binding7 :
    ProgramCorrespondence names (slice donorBody 209 17) (slice targetBody 209 17) := by
  prove_reduction_correspondence

theorem bounds7 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 209 17) := by
  prove_bound_transfer capacity

theorem binding8 :
    ProgramCorrespondence names (slice donorBody 226 17) (slice targetBody 226 17) := by
  prove_reduction_correspondence

theorem bounds8 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 226 17) := by
  prove_bound_transfer capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidatePreparationSource.ScorePreparation
