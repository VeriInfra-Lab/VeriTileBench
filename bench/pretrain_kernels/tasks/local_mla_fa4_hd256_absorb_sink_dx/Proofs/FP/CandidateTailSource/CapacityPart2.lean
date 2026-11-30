import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports2 : List RegionName := ["candidate_vadd_21", "candidate_vadd_22", "candidate_vadd_23", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_15"]

theorem capacity2 (r : RegionName) (seen : r ∈ ports2) :
    former r = sourceBounds names limits r := by
  have checks : ports2.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity2

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
