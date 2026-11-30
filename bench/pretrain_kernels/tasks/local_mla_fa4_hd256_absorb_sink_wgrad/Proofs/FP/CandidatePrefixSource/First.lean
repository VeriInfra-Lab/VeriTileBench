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

theorem source0 :
    ProgramCorrespondence names (slice reference 0 20) (slice target 0 20) := by
  prove_reduction_correspondence

theorem capacity0 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice reference 0 20) := by
  prove_bound_transfer capacity

theorem source1 :
    ProgramCorrespondence names (slice reference 20 20) (slice target 20 20) := by
  prove_reduction_correspondence

theorem capacity1 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice reference 20 20) := by
  prove_bound_transfer capacity

#axiomsClean source0
#axiomsClean capacity0
#axiomsClean source1
#axiomsClean capacity1

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource
