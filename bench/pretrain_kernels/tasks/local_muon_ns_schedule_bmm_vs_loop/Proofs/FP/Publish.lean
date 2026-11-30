import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.Publish

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.Publish
open VeriTile Triton
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Publish (source)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

theorem original_source :
    (source "vselect_scatter_11").surfaceBody = StageSources.originalStages[160]! := rfl

theorem candidate_source :
    (source "candidate_vadd").surfaceBody = StageSources.candidateStages[37]! := rfl

#axiomsClean original_source
#axiomsClean candidate_source

end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.Publish
