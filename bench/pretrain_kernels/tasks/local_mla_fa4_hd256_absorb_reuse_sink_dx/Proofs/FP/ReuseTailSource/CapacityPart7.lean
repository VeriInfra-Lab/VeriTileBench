import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports7 : List RegionName := ["candidate_vmul_50", "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53", "candidate_vmul_54", "candidate_vneg", "candidate_vneg_1", "candidate_vpow_3", "candidate_vpow_4"]

theorem capacity7 (r : RegionName) (seen : r ∈ ports7) :
    former r = sourceBounds names limits r := by
  have checks : ports7.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity7

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
