import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports10 : List RegionName := ["candidate_vto_copy_18", "candidate_vto_copy_2", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "candidate_vto_copy_44", "candidate_vto_copy_45"]

theorem capacity10 (r : RegionName) (seen : r ∈ ports10) :
    former r = sourceBounds names limits r := by
  have checks : ports10.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity10

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
