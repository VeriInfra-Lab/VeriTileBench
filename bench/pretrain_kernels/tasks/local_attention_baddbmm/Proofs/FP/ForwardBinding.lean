import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Kernels

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
set_option maxRecDepth 21000
set_option maxHeartbeats 7500000

theorem originalForward_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm.Kernels.original.surfaceBody=oldForwardProgram := rfl

#axiomsClean originalForward_source

theorem candidateForward_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm.Kernels.candidate.surfaceBody=newForwardProgram := rfl

#axiomsClean candidateForward_source

end VeriTile.Triton.FP.BaddbmmMask
