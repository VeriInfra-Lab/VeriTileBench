import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At462

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange


namespace At462

private def port_candidate_vmasked_fill_1  : RegionName := "candidate_vmasked_fill_1"
private def port_candidate_vsoftmax_1  : RegionName := "candidate_vsoftmax_1"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_1 := port_candidate_vmasked_fill_1
  let port_candidate_vsoftmax_1 := port_candidate_vsoftmax_1
  triton {
    r92_z = tl.arange($(n))
    r92_lane = tl.arange($(64))
    r92_row_values = tl.load($(port_candidate_vmasked_fill_1) + ((((r92_z[:, None] / $(2048)) % $(8)) * $(2048)) + (((r92_z[:, None] / $(64)) % $(32)) * $(64)) + (r92_lane[None, :] % $(64))), dtype=tl.float32)
    r92_maximum = tl.max(r92_row_values, axis=1, keep_dims=true)
    r92_weights = tl.exp(r92_row_values - r92_maximum)
    r92_total = tl.sum(r92_weights, axis=1)
    r92_maximum = tl.max(r92_row_values, axis=1)
    r92_value = tl.exp(tl.load($(port_candidate_vmasked_fill_1) + ((((r92_z / $(2048)) % $(8)) * $(2048)) + (((r92_z / $(64)) % $(32)) * $(64)) + (r92_z % $(64))), dtype=tl.float32) - r92_maximum) / r92_total
    r92_value = r92_value.to(tl.float32)
    r92_value = tl.broadcast_to(r92_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_1) + r92_z, r92_value)
  }

private theorem exact_source  : (code 16384).surfaceBody = slice body 462 11 := by
  rfl

def evaluate (M : Algebra Word) (n : Nat)  (s : State Word) :
    {t : State Word // run (model M) (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 16384)
    (in0 : 16384 ≤ limits (port_candidate_vmasked_fill_1)) (out : n ≤ limits (port_candidate_vsoftmax_1)) :
    Safety.traceSafeList (model M) limits (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | first | exact i.isLt.trans_le out | exact Nat.lt_of_lt_of_le (by omega) out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 462 11) s t := by
  let t := evaluate M 16384 s
  exact ⟨t.val, pin ⟨t.property, safe M 16384 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At462

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At462
