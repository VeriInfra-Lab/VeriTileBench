import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports9 : List RegionName := ["candidate_vsub_11", "candidate_vsub_9", "candidate_vsum_2", "candidate_vsum_3", "candidate_vsum_4", "candidate_vsum_5", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_16"]

theorem capacity9 (r : RegionName) (seen : r ∈ ports9) :
    former r = sourceBounds names limits r := by
  have checks : ports9.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity9

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
