import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
import bench.pretrain_kernels.tasks.local_route_expert_bias.Kernels

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

theorem biased_original :
    VeriTile.Bench.PretrainKernels.local_route_expert_bias.Kernels.original.surfaceBody =
      biasedBody (biasedScratch Bool.false) := rfl

#axiomsClean biased_original

theorem biased_candidate :
    VeriTile.Bench.PretrainKernels.local_route_expert_bias.Kernels.candidate.surfaceBody =
      biasedBody (biasedScratch Bool.true) := rfl

#axiomsClean biased_candidate

end
end VeriTile.Triton.FP.RouterScratch
