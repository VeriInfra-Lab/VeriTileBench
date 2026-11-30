import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SourceLayout

open VeriTile Triton

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

abbrev original := Kernels.original.surfaceBody
abbrev candidate := Kernels.candidate.surfaceBody

private abbrev forwardOriginal :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Kernels.original.surfaceBody
private abbrev forwardCandidate :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Kernels.candidate.surfaceBody

theorem original_length : original.length = 375 := rfl
theorem candidate_length : candidate.length = 579 := rfl

theorem original_parameters : forwardOriginal.take 85 = original.take 85 := rfl

theorem candidate_parameters : forwardCandidate.take 85 = candidate.take 85 := rfl

/-- The final rotary preparation precedes the candidate's gradient projection. -/
theorem candidate_preparation :
    (forwardCandidate.drop 196).take 70 = (candidate.drop 196).take 70 := rfl

/-- From the query rotation through the score and additive causal mask. -/
theorem original_scores :
    (forwardOriginal.drop 213).take 94 = (original.drop 213).take 94 := rfl

#axiomsClean original_length
#axiomsClean candidate_length
#axiomsClean original_parameters
#axiomsClean candidate_parameters
#axiomsClean candidate_preparation
#axiomsClean original_scores

end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.SourceLayout
