import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports14 : List RegionName := ["candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_5", "candidate_vto_copy_50", "candidate_vto_copy_51", "candidate_vto_copy_52"]

theorem capacity14 (r : RegionName) (seen : r ∈ ports14) :
    former r = sourceBounds names limits r := by
  have checks : ports14.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity14

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
