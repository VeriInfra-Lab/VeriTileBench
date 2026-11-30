import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.SourceLayout

open VeriTile Triton

set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

abbrev reference := Kernels.original.surfaceBody
abbrev candidate := Kernels.candidate.surfaceBody

private abbrev plainReference :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_fwd.Kernels.original.surfaceBody
private abbrev rotaryReference :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.original.surfaceBody
private abbrev rotaryCandidate :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody

theorem reference_length : reference.length = 403 := rfl

theorem candidate_length : candidate.length = 448 := rfl

theorem reference_parameters : plainReference.take 80 = reference.take 80 := rfl

/-- The reference builds the same rotary tables for both key projection schedules. -/
theorem reference_angles :
    (rotaryReference.drop 80).take 69 = (reference.drop 80).take 69 := rfl

theorem candidate_query_rotation :
    (rotaryCandidate.drop 186).take 70 = (candidate.drop 186).take 70 := rfl

theorem reference_attention :
    rotaryReference.drop 332 = reference.drop 332 := rfl

#axiomsClean reference_length
#axiomsClean candidate_length
#axiomsClean reference_parameters
#axiomsClean reference_angles
#axiomsClean candidate_query_rotation
#axiomsClean reference_attention

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.SourceLayout
