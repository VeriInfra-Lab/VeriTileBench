import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports7 : List RegionName := ["candidate_vmul_6", "candidate_vmul_7", "candidate_vmul_8", "candidate_vmul_9", "candidate_vpow_1", "candidate_vpow_2", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsoftmax"]

theorem capacity7 (r : RegionName) (seen : r ∈ ports7) :
    former r = sourceBounds names limits r := by
  have checks : ports7.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity7

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource
