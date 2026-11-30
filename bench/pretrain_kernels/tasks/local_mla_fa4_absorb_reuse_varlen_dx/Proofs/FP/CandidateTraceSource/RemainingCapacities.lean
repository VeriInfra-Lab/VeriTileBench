import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.Names

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource

open VeriTile Triton FP.Structural RegisterRenaming
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private theorem capacities_120 :
    ((ports.drop 120).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_144 :
    ((ports.drop 144).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_168 :
    ((ports.drop 168).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_192 :
    ((ports.drop 192).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_216 :
    ((ports.drop 216).take 24).all agrees = Bool.true := by
  decide +kernel

private theorem capacities_240 :
    ((ports.drop 240).take 24).all agrees = Bool.true := by
  decide +kernel

theorem remainingCapacities : (ports.drop 120).all agrees = Bool.true := by
  change (ports.drop 120).all agrees = Bool.true
  refine capacity_append 120 capacities_120 ?_
  change (ports.drop 144).all agrees = Bool.true
  refine capacity_append 144 capacities_144 ?_
  change (ports.drop 168).all agrees = Bool.true
  refine capacity_append 168 capacities_168 ?_
  change (ports.drop 192).all agrees = Bool.true
  refine capacity_append 192 capacities_192 ?_
  change (ports.drop 216).all agrees = Bool.true
  refine capacity_append 216 capacities_216 ?_
  change (ports.drop 240).all agrees = Bool.true
  refine capacity_append 240 capacities_240 ?_
  decide +kernel

#axiomsClean remainingCapacities

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource
