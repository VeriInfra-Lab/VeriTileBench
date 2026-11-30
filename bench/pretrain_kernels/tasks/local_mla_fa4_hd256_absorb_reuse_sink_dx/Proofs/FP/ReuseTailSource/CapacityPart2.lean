import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports2 : List RegionName := ["candidate_vadd_22", "candidate_vadd_23", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_17", "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_20", "candidate_vbmm_21"]

theorem capacity2 (r : RegionName) (seen : r ∈ ports2) :
    former r = sourceBounds names limits r := by
  have checks : ports2.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity2

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
