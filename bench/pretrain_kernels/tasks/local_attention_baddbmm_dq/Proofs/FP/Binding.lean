import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Kernels
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000

theorem originalQuery_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dq.Kernels.original.surfaceBody = oldQueryProgram := rfl

#axiomsClean originalQuery_source

theorem candidateQuery_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dq.Kernels.candidate.surfaceBody = newQueryProgram := rfl

#axiomsClean candidateQuery_source

end
end VeriTile.Triton.FP.BaddbmmMask
