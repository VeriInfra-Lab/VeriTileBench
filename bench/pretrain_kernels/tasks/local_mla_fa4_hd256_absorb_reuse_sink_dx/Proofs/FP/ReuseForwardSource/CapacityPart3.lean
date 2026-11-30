import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseForwardSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports3 : List RegionName := ["candidate_vcat_4", "candidate_vcat_5", "candidate_vgt", "candidate_vgt_1", "candidate_vlogsumexp", "candidate_vlogsumexp_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmean"]

theorem capacity3 (r : RegionName) (seen : r ∈ ports3) :
    former r = sourceBounds names limits r := by
  have checks : ports3.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity3

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseForwardSource
