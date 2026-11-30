import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports3 : List RegionName := ["candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_20", "candidate_vbmm_21", "candidate_vbmm_5", "candidate_vcat_11", "candidate_vcat_12"]

theorem capacity3 (r : RegionName) (seen : r ∈ ports3) :
    former r = sourceBounds names limits r := by
  have checks : ports3.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity3

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
