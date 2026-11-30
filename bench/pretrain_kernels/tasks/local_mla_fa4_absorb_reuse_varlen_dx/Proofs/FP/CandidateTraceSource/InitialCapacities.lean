import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource

open VeriTile Triton FP.Structural RegisterRenaming
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private theorem capacities_0 :
    ((ports.drop 0).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_24 :
    ((ports.drop 24).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_48 :
    ((ports.drop 48).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_72 :
    ((ports.drop 72).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_96 :
    ((ports.drop 96).take 24).all agrees = Bool.true := by
  decide +kernel

theorem initialCapacities (remaining : (ports.drop 120).all agrees = Bool.true) :
    ports.all agrees = Bool.true := by
  change (ports.drop 0).all agrees = Bool.true
  refine capacity_append 0 capacities_0 ?_
  change (ports.drop 24).all agrees = Bool.true
  refine capacity_append 24 capacities_24 ?_
  change (ports.drop 48).all agrees = Bool.true
  refine capacity_append 48 capacities_48 ?_
  change (ports.drop 72).all agrees = Bool.true
  refine capacity_append 72 capacities_72 ?_
  change (ports.drop 96).all agrees = Bool.true
  refine capacity_append 96 capacities_96 ?_
  exact remaining

#axiomsClean initialCapacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource
