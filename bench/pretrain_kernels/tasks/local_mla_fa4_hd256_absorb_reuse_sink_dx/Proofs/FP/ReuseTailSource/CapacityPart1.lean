import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports1 : List RegionName := ["candidate_vadd_13", "candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17", "candidate_vadd_18", "candidate_vadd_19", "candidate_vadd_20", "candidate_vadd_21"]

theorem capacity1 (r : RegionName) (seen : r ∈ ports1) :
    former r = sourceBounds names limits r := by
  have checks : ports1.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity1

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
