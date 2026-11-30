import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReuseTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports6 : List RegionName := ["candidate_vmul_41", "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45", "candidate_vmul_46", "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49"]

theorem capacity6 (r : RegionName) (seen : r ∈ ports6) :
    former r = sourceBounds names limits r := by
  have checks : ports6.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity6

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReuseTailSource
