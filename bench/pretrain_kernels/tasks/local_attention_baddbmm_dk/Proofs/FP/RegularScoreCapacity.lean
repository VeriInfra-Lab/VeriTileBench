import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradNumerics

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section

structure RegularScoreCapacity (bounds : RegionName → Nat) : Prop where
  query : 524288 ≤ bounds "input0"
  key : 262144 ≤ bounds "input1"
  mask : 16384 ≤ bounds "vtriu"
  maskValue : 32768 ≤ bounds "vmasked_fill"
  dot : 524288 ≤ bounds "vbmm"
  scale : 524288 ≤ bounds "vmul"
  added : 524288 ≤ bounds "vadd"
  widen : 524288 ≤ bounds "vto_copy"
  softmax : 524288 ≤ bounds "vsoftmax"
  newDot : 524288 ≤ bounds "candidate_vbaddbmm"
  newWiden : 524288 ≤ bounds "candidate_vto_copy"
  newMask : 16384 ≤ bounds "candidate_vtriu"
  newFilled : 524288 ≤ bounds "candidate_vmasked_fill"
  newSoftmax : 524288 ≤ bounds "candidate_vsoftmax"

theorem value_score_capacity : RegularScoreCapacity (valueBounds Bool.false) := by
  constructor <;> decide +kernel

/-- Query gradients have no grouped-head buffers. -/
def regularDerivativeBounds (hasSum : Bool) (r : RegionName) : Nat :=
  if hasSum then regularGradBounds r
  else if r="vsum_1" ∨ r="candidate_vsum_1" then 0
  else regularGradBounds r

theorem gradient_score_capacity (hasSum : Bool) : RegularScoreCapacity (regularDerivativeBounds hasSum) := by
  cases hasSum <;> constructor <;> decide +kernel

#axiomsClean value_score_capacity
#axiomsClean gradient_score_capacity
end
end VeriTile.Triton.FP.BaddbmmMask
