import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.InitialCapacities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.CandidateTraceSource.RemainingCapacities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource

open VeriTile Triton FP.Structural RegisterRenaming
noncomputable section

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp (initialCapacities remainingCapacities) r seen)

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_dx.CandidateTraceSource
