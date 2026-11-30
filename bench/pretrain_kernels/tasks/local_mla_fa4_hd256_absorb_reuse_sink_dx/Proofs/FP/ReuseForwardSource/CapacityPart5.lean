import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports5 : List RegionName := ["candidate_vmul", "candidate_vmul_1", "candidate_vmul_10", "candidate_vmul_11", "candidate_vmul_12", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16"]

theorem capacity5 (r : RegionName) (seen : r ∈ ports5) :
    former r = sourceBounds names limits r := by
  have checks : ports5.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity5

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource
