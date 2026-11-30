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

theorem source4 :
    ProgramCorrespondence names (slice reference 94 5) (slice target 85 5) := by
  prove_reduction_correspondence

theorem capacity4 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice reference 94 5) := by
  prove_bound_transfer capacity

#axiomsClean source4
#axiomsClean capacity4

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource
