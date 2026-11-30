import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout

open VeriTile Triton

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def referenceBody (shifted : Bool) : List ComputeStmt :=
  if shifted then VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels.original.surfaceBody
  else Kernels.original.surfaceBody

def candidateBody (shifted : Bool) : List ComputeStmt :=
  if shifted then VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels.candidate.surfaceBody
  else Kernels.candidate.surfaceBody

def referencePrefix : List ComputeStmt := (referenceBody Bool.false).take 84
def referencePosition (shifted : Bool) : List ComputeStmt := ((referenceBody shifted).drop 84).take 4
def referenceTail : List ComputeStmt := (referenceBody Bool.false).drop 88

def candidatePrefix : List ComputeStmt := (candidateBody Bool.false).take 206
def candidatePosition (shifted : Bool) : List ComputeStmt := ((candidateBody shifted).drop 206).take 5
def candidateTail : List ComputeStmt := (candidateBody Bool.false).drop 211

private theorem reference_prefix_shifted : (referenceBody Bool.true).take 84 = referencePrefix := rfl
private theorem reference_tail_shifted : (referenceBody Bool.true).drop 88 = referenceTail := rfl
private theorem candidate_prefix_shifted : (candidateBody Bool.true).take 206 = candidatePrefix := rfl
private theorem candidate_tail_shifted : (candidateBody Bool.true).drop 211 = candidateTail := rfl

private theorem split_body (body : List ComputeStmt) (before position : Nat) :
    body.take before ++ (((body.drop before).take position) ++ body.drop (before + position)) = body := by
  rw [← List.drop_drop (i := position) (j := before) (l := body),
    List.take_append_drop, List.take_append_drop]

/-- The two reference programs differ only in the complete write of the shifted positions. -/
theorem reference (shifted : Bool) :
    referencePrefix ++ (referencePosition shifted ++ referenceTail) = referenceBody shifted := by
  cases shifted
  · exact split_body (referenceBody Bool.false) 84 4
  · exact reference_tail_shifted ▸ reference_prefix_shifted ▸ split_body (referenceBody Bool.true) 84 4

/-- The two candidate programs differ only in the complete write of the rotary angles. -/
theorem candidate (shifted : Bool) :
    candidatePrefix ++ (candidatePosition shifted ++ candidateTail) = candidateBody shifted := by
  cases shifted
  · exact split_body (candidateBody Bool.false) 206 5
  · exact candidate_tail_shifted ▸ candidate_prefix_shifted ▸ split_body (candidateBody Bool.true) 206 5

#axiomsClean reference_prefix_shifted
#axiomsClean reference_tail_shifted
#axiomsClean candidate_prefix_shifted
#axiomsClean candidate_tail_shifted
#axiomsClean split_body
#axiomsClean reference
#axiomsClean candidate

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout
