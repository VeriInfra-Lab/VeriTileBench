import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
import bench.pretrain_kernels.tasks.local_route.Kernels

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

theorem plain_original :
    VeriTile.Bench.PretrainKernels.local_route.Kernels.original.surfaceBody =
      plainBody (plainScratch Bool.false) := rfl

#axiomsClean plain_original

theorem plain_candidate :
    VeriTile.Bench.PretrainKernels.local_route.Kernels.candidate.surfaceBody =
      plainBody (plainScratch Bool.true) := rfl

#axiomsClean plain_candidate

end
end VeriTile.Triton.FP.RouterScratch
