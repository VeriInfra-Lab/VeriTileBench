import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice968

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (limits)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open ProjectionSource (body)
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


namespace At968

private def port_candidate_vbmm_28  : RegionName := "candidate_vbmm_28"
private def port_candidate_vmul_32  : RegionName := "candidate_vmul_32"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_28 := port_candidate_vbmm_28
  let port_candidate_vmul_32 := port_candidate_vmul_32
  triton {
    r190_z = tl.arange($(n))
    r190_value = (tl.load($(port_candidate_vbmm_28) + ((((r190_z / $(432)) % $(8)) * $(432)) + (((r190_z / $(36)) % $(12)) * $(36)) + (r190_z % $(36))), dtype=tl.float32) * 0.07216878364870322)
    r190_value = r190_value.to(tl.float32)
    r190_value = tl.broadcast_to(r190_value, [$(n)])
    tl.store($(port_candidate_vmul_32) + r190_z, r190_value)
  }

private theorem exact_source  : (code 3456).surfaceBody = slice body 968 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 3456)
    (in0 : 3456 ≤ limits (port_candidate_vbmm_28)) (out : n ≤ limits (port_candidate_vmul_32)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 968 5) s t := by
  let t := evaluate M 3456 s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At968

namespace At973

private def port_candidate_vadd_17  : RegionName := "candidate_vadd_17"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_17 := port_candidate_vadd_17
  triton {
    r191_z = tl.arange($(n))
    r191_value = (tl.cast(r191_z, tl.int64) + tl.full([], $(36), dtype=tl.int64))
    r191_value = tl.broadcast_to(r191_value, [$(n)])
    tl.store($(port_candidate_vadd_17) + r191_z, r191_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 973 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 12)
     (out : n ≤ limits (port_candidate_vadd_17)) :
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
    | exact i.isLt.trans_le out

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 973 4) s t := by
  let t := evaluate M 12 s
  exact ⟨t.val, pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At973

namespace At977

private def port_candidate_vadd_17  : RegionName := "candidate_vadd_17"
private def port_candidate_vsub_18  : RegionName := "candidate_vsub_18"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_17 := port_candidate_vadd_17
  let port_candidate_vsub_18 := port_candidate_vsub_18
  triton {
    r192_z = tl.arange($(n))
    r192_value = (tl.load($(port_candidate_vadd_17) + r192_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r192_value = tl.broadcast_to(r192_value, [$(n)])
    tl.store($(port_candidate_vsub_18) + r192_z, r192_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 977 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 12)
    (in0 : 12 ≤ limits (port_candidate_vadd_17)) (out : n ≤ limits (port_candidate_vsub_18)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 977 4) s t := by
  let t := evaluate M 12 s
  exact ⟨t.val, pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At977

namespace At981

private def port_candidate_vsub_18  : RegionName := "candidate_vsub_18"
private def port_candidate_vgt_9  : RegionName := "candidate_vgt_9"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_18 := port_candidate_vsub_18
  let port_candidate_vgt_9 := port_candidate_vgt_9
  triton {
    r193_z = tl.arange($(n))
    r193_value = (tl.cast((r193_z % $(36)), tl.int64) > tl.load($(port_candidate_vsub_18) + ((r193_z / $(36)) % $(12)), dtype=tl.int64))
    r193_value = tl.broadcast_to(r193_value, [$(n)])
    tl.store($(port_candidate_vgt_9) + r193_z, r193_value)
  }

private theorem exact_source  : (code 432).surfaceBody = slice body 981 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 432)
    (in0 : 12 ≤ limits (port_candidate_vsub_18)) (out : n ≤ limits (port_candidate_vgt_9)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 981 4) s t := by
  let t := evaluate M 432 s
  exact ⟨t.val, pin ⟨t.property, safe M 432 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At981

namespace At985

private def port_candidate_vgt_9  : RegionName := "candidate_vgt_9"
private def port_candidate_vmul_32  : RegionName := "candidate_vmul_32"
private def port_candidate_vmasked_fill_9  : RegionName := "candidate_vmasked_fill_9"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_9 := port_candidate_vgt_9
  let port_candidate_vmul_32 := port_candidate_vmul_32
  let port_candidate_vmasked_fill_9 := port_candidate_vmasked_fill_9
  triton {
    r194_z = tl.arange($(n))
    r194_value = tl.where(tl.load($(port_candidate_vgt_9) + ((((r194_z / $(36)) % $(12)) * $(36)) + (r194_z % $(36))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_32) + ((((r194_z / $(432)) % $(8)) * $(432)) + (((r194_z / $(36)) % $(12)) * $(36)) + (r194_z % $(36))), dtype=tl.float32))
    r194_value = r194_value.to(tl.float32)
    r194_value = tl.broadcast_to(r194_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_9) + r194_z, r194_value)
  }

private theorem exact_source  : (code 3456).surfaceBody = slice body 985 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 3456)
    (in0 : 432 ≤ limits (port_candidate_vgt_9)) (in1 : 3456 ≤ limits (port_candidate_vmul_32)) (out : n ≤ limits (port_candidate_vmasked_fill_9)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 985 5) s t := by
  let t := evaluate M 3456 s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At985

namespace At990

private def port_candidate_vmasked_fill_9  : RegionName := "candidate_vmasked_fill_9"
private def port_candidate_vsoftmax_9  : RegionName := "candidate_vsoftmax_9"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_9 := port_candidate_vmasked_fill_9
  let port_candidate_vsoftmax_9 := port_candidate_vsoftmax_9
  triton {
    r195_z = tl.arange($(n))
    r195_lane = tl.arange($(36))
    r195_row_values = tl.load($(port_candidate_vmasked_fill_9) + ((((r195_z[:, None] / $(432)) % $(8)) * $(432)) + (((r195_z[:, None] / $(36)) % $(12)) * $(36)) + (r195_lane[None, :] % $(36))), dtype=tl.float32)
    r195_maximum = tl.max(r195_row_values, axis=1, keep_dims=true)
    r195_weights = tl.exp(r195_row_values - r195_maximum)
    r195_total = tl.sum(r195_weights, axis=1)
    r195_maximum = tl.max(r195_row_values, axis=1)
    r195_value = tl.exp(tl.load($(port_candidate_vmasked_fill_9) + ((((r195_z / $(432)) % $(8)) * $(432)) + (((r195_z / $(36)) % $(12)) * $(36)) + (r195_z % $(36))), dtype=tl.float32) - r195_maximum) / r195_total
    r195_value = r195_value.to(tl.float32)
    r195_value = tl.broadcast_to(r195_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_9) + r195_z, r195_value)
  }

private theorem exact_source  : (code 3456).surfaceBody = slice body 990 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 3456)
    (in0 : 3456 ≤ limits (port_candidate_vmasked_fill_9)) (out : n ≤ limits (port_candidate_vsoftmax_9)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 990 11) s t := by
  let t := evaluate M 3456 s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At990

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice968
