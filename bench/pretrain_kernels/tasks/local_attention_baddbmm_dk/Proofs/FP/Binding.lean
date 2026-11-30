import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Kernels
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000

theorem originalKey_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dk.Kernels.original.surfaceBody = oldKeyProgram := rfl

#axiomsClean originalKey_source

theorem candidateKey_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_dk.Kernels.candidate.surfaceBody = newKeyProgram := rfl

#axiomsClean candidateKey_source

end
end VeriTile.Triton.FP.BaddbmmMask
