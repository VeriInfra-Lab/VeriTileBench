import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Kernels

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
set_option maxRecDepth 21000
set_option maxHeartbeats 7500000

theorem originalMlaValue_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dv.Kernels.original.surfaceBody=oldMlaValueProgram := rfl

#axiomsClean originalMlaValue_source

theorem candidateMlaValue_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dv.Kernels.candidate.surfaceBody=newMlaValueProgram := rfl

#axiomsClean candidateMlaValue_source

end VeriTile.Triton.FP.BaddbmmMask
