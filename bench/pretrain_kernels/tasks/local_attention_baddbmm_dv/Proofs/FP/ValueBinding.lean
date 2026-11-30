import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Kernels

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
set_option maxRecDepth 21000
set_option maxHeartbeats 7500000

theorem originalValue_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dv.Kernels.original.surfaceBody=oldValueProgram := rfl

#axiomsClean originalValue_source

theorem candidateValue_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dv.Kernels.candidate.surfaceBody=newValueProgram := rfl

#axiomsClean candidateValue_source

end VeriTile.Triton.FP.BaddbmmMask
