import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports4 : List RegionName := ["candidate_vcat_3", "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vdiv", "candidate_vdiv_1"]

theorem capacity4 (r : RegionName) (seen : r ∈ ports4) :
    former r = sourceBounds names limits r := by
  have checks : ports4.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity4

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
