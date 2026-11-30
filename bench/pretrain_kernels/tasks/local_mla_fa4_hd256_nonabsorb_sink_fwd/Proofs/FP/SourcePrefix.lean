import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SourcePrefix

set_option maxRecDepth 16000

/-- The two source pairs share their respective input preparation before the
sink-logit computation starts. -/
theorem original_prefix :
    Kernels.original.surfaceBody.take 80 =
      VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd.Kernels.original.surfaceBody.take 80 := rfl

#axiomsClean original_prefix

theorem candidate_prefix :
    Kernels.candidate.surfaceBody.take 80 =
      VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_fwd.Kernels.candidate.surfaceBody.take 80 := rfl

#axiomsClean candidate_prefix

end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SourcePrefix
