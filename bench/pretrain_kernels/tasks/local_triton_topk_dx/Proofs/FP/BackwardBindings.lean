import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchSource
import bench.pretrain_kernels.tasks.local_triton_topk_dx.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

theorem backward_original :
    VeriTile.Bench.PretrainKernels.local_triton_topk_dx.Kernels.original.surfaceBody =
      backwardBody (scratchBindings Bool.false) := rfl

theorem backward_candidate :
    VeriTile.Bench.PretrainKernels.local_triton_topk_dx.Kernels.candidate.surfaceBody =
      backwardBody (scratchBindings Bool.true) := rfl


#axiomsClean backward_original
#axiomsClean backward_candidate

end
end VeriTile.Triton.FP.StableTopKScratch
