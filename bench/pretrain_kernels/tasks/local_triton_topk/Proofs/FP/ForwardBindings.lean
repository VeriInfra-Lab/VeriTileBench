import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchSource
import bench.pretrain_kernels.tasks.local_triton_topk.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

theorem forward_original :
    VeriTile.Bench.PretrainKernels.local_triton_topk.Kernels.original.surfaceBody =
      forwardBody (scratchBindings Bool.false) := rfl

theorem forward_candidate :
    VeriTile.Bench.PretrainKernels.local_triton_topk.Kernels.candidate.surfaceBody =
      forwardBody (scratchBindings Bool.true) := rfl


#axiomsClean forward_original
#axiomsClean forward_candidate

end
end VeriTile.Triton.FP.StableTopKScratch
