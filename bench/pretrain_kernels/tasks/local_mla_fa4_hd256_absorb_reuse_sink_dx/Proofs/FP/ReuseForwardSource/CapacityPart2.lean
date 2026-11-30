import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports2 : List RegionName := ["candidate_vadd_9", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vcat", "candidate_vcat_1", "candidate_vcat_2", "candidate_vcat_3"]

theorem capacity2 (r : RegionName) (seen : r ∈ ports2) :
    former r = sourceBounds names limits r := by
  have checks : ports2.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity2

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource
