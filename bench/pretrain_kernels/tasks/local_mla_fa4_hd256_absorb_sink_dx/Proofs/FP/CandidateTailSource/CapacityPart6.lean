import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports6 : List RegionName := ["candidate_vmm_9", "candidate_vmul_23", "candidate_vmul_24", "candidate_vmul_25", "candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30"]

theorem capacity6 (r : RegionName) (seen : r ∈ ports6) :
    former r = sourceBounds names limits r := by
  have checks : ports6.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity6

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
