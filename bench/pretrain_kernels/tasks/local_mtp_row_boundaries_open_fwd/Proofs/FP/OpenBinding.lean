import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_open_fwd.Kernels

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem original_open_source :
    VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_open_fwd.Kernels.original.surfaceBody=originalOpenBody := rfl

#axiomsClean original_open_source

theorem candidate_open_source :
    VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_open_fwd.Kernels.candidate.surfaceBody=candidateOpenBody := rfl

#axiomsClean candidate_open_source

end VeriTile.Triton.FP.MTPBoundary
