import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Kernels

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem original_closed_source :
    VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.Kernels.original.surfaceBody=originalClosedBody := rfl

#axiomsClean original_closed_source

theorem candidate_closed_source :
    VeriTile.Bench.PretrainKernels.local_mtp_row_boundaries_closed_fwd.Kernels.candidate.surfaceBody=candidateClosedBody := rfl

#axiomsClean candidate_closed_source

end VeriTile.Triton.FP.MTPBoundary
