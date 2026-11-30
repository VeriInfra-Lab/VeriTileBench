import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports4 : List RegionName := ["candidate_vgt_5", "candidate_vmasked_fill_7", "candidate_vmm_10", "candidate_vmm_11", "candidate_vmm_9", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30", "candidate_vmul_31"]

theorem capacity4 (r : RegionName) (seen : r ∈ ports4) :
    former r = sourceBounds names limits r := by
  have checks : ports4.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity4

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
