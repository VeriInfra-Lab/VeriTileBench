import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidatePrefixSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000
attribute [local irreducible] Transfers

theorem source2 :
    ProgramCorrespondence names (slice reference 40 20) (slice target 40 20) := by
  prove_reduction_correspondence

theorem capacity2 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice reference 40 20) := by
  prove_bound_transfer capacity

theorem source3 :
    ProgramCorrespondence names (slice reference 60 25) (slice target 60 25) := by
  prove_reduction_correspondence

theorem capacity3 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice reference 60 25) := by
  prove_bound_transfer capacity

#axiomsClean source2
#axiomsClean capacity2
#axiomsClean source3
#axiomsClean capacity3

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource
