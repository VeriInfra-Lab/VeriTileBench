import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout

open VeriTile Triton

set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

def referenceBody (shifted : Bool) : List ComputeStmt :=
  if shifted then VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.Kernels.original.surfaceBody
  else Kernels.original.surfaceBody

def candidateBody (shifted : Bool) : List ComputeStmt :=
  if shifted then VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.Kernels.candidate.surfaceBody
  else Kernels.candidate.surfaceBody

private abbrev absorbReference := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.referenceBody
private abbrev absorbCandidate := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody

theorem reference_length (shifted : Bool) : (referenceBody shifted).length = 440 := by
  cases shifted <;> rfl

theorem candidate_length (shifted : Bool) : (candidateBody shifted).length = 514 := by
  cases shifted <;> rfl

/-- The two sequence layouts share the complete suffix following the position write. -/
theorem reference_same_tail :
    (referenceBody Bool.true).drop 88 = (referenceBody Bool.false).drop 88 := rfl

theorem candidate_same_tail :
    (candidateBody Bool.true).drop 211 = (candidateBody Bool.false).drop 211 := rfl

/-- Both score layouts construct the same rotary tables and position mask. -/
theorem reference_angles_mask (shifted : Bool) :
    ((absorbReference shifted).drop 80).take 115 =
      ((referenceBody shifted).drop 80).take 115 := by
  cases shifted <;> rfl

theorem reference_query (shifted : Bool) :
    ((absorbReference shifted).drop 195).take 57 =
      ((referenceBody shifted).drop 195).take 57 := by
  cases shifted <;> rfl

theorem reference_query_rotation (shifted : Bool) :
    ((absorbReference shifted).drop 309).take 35 =
      ((referenceBody shifted).drop 309).take 35 := by
  cases shifted <;> rfl

theorem reference_attention (shifted : Bool) :
    ((absorbReference shifted).drop 369).take 71 =
      ((referenceBody shifted).drop 369).take 71 := by
  cases shifted <;> rfl

theorem candidate_query (shifted : Bool) :
    ((absorbCandidate shifted).drop 80).take 57 =
      ((candidateBody shifted).drop 80).take 57 := by
  cases shifted <;> rfl

theorem candidate_rotary_first (shifted : Bool) :
    ((absorbCandidate shifted).drop 186).take 100 =
      ((candidateBody shifted).drop 186).take 100 := by
  cases shifted <;> rfl


#axiomsClean reference_length
#axiomsClean candidate_length
#axiomsClean reference_same_tail
#axiomsClean candidate_same_tail
#axiomsClean reference_angles_mask
#axiomsClean reference_query
#axiomsClean reference_query_rotation
#axiomsClean reference_attention
#axiomsClean candidate_query
#axiomsClean candidate_rotary_first

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout
