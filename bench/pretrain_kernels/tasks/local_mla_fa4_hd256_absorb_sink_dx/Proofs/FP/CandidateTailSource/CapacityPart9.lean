import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.CandidateTailSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

def ports9 : List RegionName := ["candidate_vmul_49", "candidate_vmul_50", "candidate_vmul_51", "candidate_vmul_52", "candidate_vmul_53", "candidate_vmul_54", "candidate_vneg", "candidate_vneg_1", "candidate_vpow_3"]

theorem capacity9 (r : RegionName) (seen : r ∈ ports9) :
    former r = sourceBounds names limits r := by
  have checks : ports9.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checks r seen)

#axiomsClean capacity9

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.CandidateTailSource
