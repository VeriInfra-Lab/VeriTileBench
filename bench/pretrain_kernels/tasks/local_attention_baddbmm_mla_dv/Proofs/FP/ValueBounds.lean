import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ForwardInputs

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section

/-- The value-gradient trace shares the score and softmax regions. Its incoming
gradient and result use different layouts, with an extra grouped-head sum. -/
def valueBounds (mla : Bool) (r : RegionName) : Nat :=
  if r="input2" then if mla then 131072 else 524288
  else if r="out" then if mla then 131072 else 262144
  else if r="vbmm_1" ∨ r="candidate_vbmm" then 0
  else if r="vbmm_2" ∨ r="candidate_vbmm_1" then if mla then 131072 else 524288
  else if r="vsum_1" ∨ r="candidate_vsum_1" then if mla then 0 else 262144
  else forwardBounds mla r

theorem value_bounds_inputs (mla : Bool) :
    131072 ≤ valueBounds mla "input2" := by cases mla <;> decide +kernel

#axiomsClean value_bounds_inputs
end
end VeriTile.Triton.FP.BaddbmmMask
