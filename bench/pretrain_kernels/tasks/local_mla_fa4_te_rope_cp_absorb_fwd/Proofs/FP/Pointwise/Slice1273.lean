import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1273

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body)
open BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange


namespace At1273

private def port_candidate_vadd_28 (reuse : Bool) : RegionName := "candidate_vadd_28"
private def port_candidate_vmul_33 (reuse : Bool) : RegionName := "candidate_vmul_33"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_28 := port_candidate_vadd_28 reuse
  let port_candidate_vmul_33 := port_candidate_vmul_33 reuse
  triton {
    r236_z = tl.arange($(n))
    r236_value = (tl.load($(port_candidate_vadd_28) + ((((r236_z / $(48)) % $(8)) * $(48)) + (((r236_z / $(12)) % $(4)) * $(12)) + (r236_z % $(12))), dtype=tl.float32) * 0.07216878364870322)
    r236_value = r236_value.to(tl.float32)
    r236_value = tl.broadcast_to(r236_value, [$(n)])
    tl.store($(port_candidate_vmul_33) + r236_z, r236_value)
  }

private theorem exact_source (reuse : Bool) : (code 384 reuse).surfaceBody = slice (body reuse) 1273 5 := by
  cases reuse <;> rfl

def evaluate (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (code n reuse).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 384)
    (in0 : 384 ≤ limits reuse (port_candidate_vadd_28 reuse)) (out : n ≤ limits reuse (port_candidate_vmul_33 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (code n reuse).surfaceBody s := by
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1273 5) s t := by
  let t := evaluate M 384 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 384 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1273

namespace At1278

private def port_candidate_vadd_29 (reuse : Bool) : RegionName := "candidate_vadd_29"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_29 := port_candidate_vadd_29 reuse
  triton {
    r237_z = tl.arange($(n))
    r237_value = (tl.cast(r237_z, tl.int64) + tl.full([], $(12), dtype=tl.int64))
    r237_value = tl.broadcast_to(r237_value, [$(n)])
    tl.store($(port_candidate_vadd_29) + r237_z, r237_value)
  }

private theorem exact_source (reuse : Bool) : (code 4 reuse).surfaceBody = slice (body reuse) 1278 4 := by
  cases reuse <;> rfl

def evaluate (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (code n reuse).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4)
     (out : n ≤ limits reuse (port_candidate_vadd_29 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (code n reuse).surfaceBody s := by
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1278 4) s t := by
  let t := evaluate M 4 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1278

namespace At1282

private def port_candidate_vadd_29 (reuse : Bool) : RegionName := "candidate_vadd_29"
private def port_candidate_vsub_19 (reuse : Bool) : RegionName := "candidate_vsub_19"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_29 := port_candidate_vadd_29 reuse
  let port_candidate_vsub_19 := port_candidate_vsub_19 reuse
  triton {
    r238_z = tl.arange($(n))
    r238_value = (tl.load($(port_candidate_vadd_29) + r238_z, dtype=tl.int64) - tl.full([], $(4), dtype=tl.int64))
    r238_value = tl.broadcast_to(r238_value, [$(n)])
    tl.store($(port_candidate_vsub_19) + r238_z, r238_value)
  }

private theorem exact_source (reuse : Bool) : (code 4 reuse).surfaceBody = slice (body reuse) 1282 4 := by
  cases reuse <;> rfl

def evaluate (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (code n reuse).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4)
    (in0 : 4 ≤ limits reuse (port_candidate_vadd_29 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_19 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (code n reuse).surfaceBody s := by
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1282 4) s t := by
  let t := evaluate M 4 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1282

namespace At1286

private def port_candidate_vsub_19 (reuse : Bool) : RegionName := "candidate_vsub_19"
private def port_candidate_vgt_10 (reuse : Bool) : RegionName := "candidate_vgt_10"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_19 := port_candidate_vsub_19 reuse
  let port_candidate_vgt_10 := port_candidate_vgt_10 reuse
  triton {
    r239_z = tl.arange($(n))
    r239_value = (tl.cast((r239_z % $(12)), tl.int64) > tl.load($(port_candidate_vsub_19) + ((r239_z / $(12)) % $(4)), dtype=tl.int64))
    r239_value = tl.broadcast_to(r239_value, [$(n)])
    tl.store($(port_candidate_vgt_10) + r239_z, r239_value)
  }

private theorem exact_source (reuse : Bool) : (code 48 reuse).surfaceBody = slice (body reuse) 1286 4 := by
  cases reuse <;> rfl

def evaluate (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (code n reuse).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 48)
    (in0 : 4 ≤ limits reuse (port_candidate_vsub_19 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_10 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (code n reuse).surfaceBody s := by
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1286 4) s t := by
  let t := evaluate M 48 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 48 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1286

namespace At1290

private def port_candidate_vgt_10 (reuse : Bool) : RegionName := "candidate_vgt_10"
private def port_candidate_vmul_33 (reuse : Bool) : RegionName := "candidate_vmul_33"
private def port_candidate_vmasked_fill_10 (reuse : Bool) : RegionName := "candidate_vmasked_fill_10"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_10 := port_candidate_vgt_10 reuse
  let port_candidate_vmul_33 := port_candidate_vmul_33 reuse
  let port_candidate_vmasked_fill_10 := port_candidate_vmasked_fill_10 reuse
  triton {
    r240_z = tl.arange($(n))
    r240_value = tl.where(tl.load($(port_candidate_vgt_10) + ((((r240_z / $(12)) % $(4)) * $(12)) + (r240_z % $(12))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_33) + ((((r240_z / $(48)) % $(8)) * $(48)) + (((r240_z / $(12)) % $(4)) * $(12)) + (r240_z % $(12))), dtype=tl.float32))
    r240_value = r240_value.to(tl.float32)
    r240_value = tl.broadcast_to(r240_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_10) + r240_z, r240_value)
  }

private theorem exact_source (reuse : Bool) : (code 384 reuse).surfaceBody = slice (body reuse) 1290 5 := by
  cases reuse <;> rfl

def evaluate (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (code n reuse).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 384)
    (in0 : 48 ≤ limits reuse (port_candidate_vgt_10 reuse)) (in1 : 384 ≤ limits reuse (port_candidate_vmul_33 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_10 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (code n reuse).surfaceBody s := by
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1290 5) s t := by
  let t := evaluate M 384 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 384 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1290

namespace At1295

private def port_candidate_vmasked_fill_10 (reuse : Bool) : RegionName := "candidate_vmasked_fill_10"
private def port_candidate_vsoftmax_10 (reuse : Bool) : RegionName := "candidate_vsoftmax_10"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_10 := port_candidate_vmasked_fill_10 reuse
  let port_candidate_vsoftmax_10 := port_candidate_vsoftmax_10 reuse
  triton {
    r241_z = tl.arange($(n))
    r241_lane = tl.arange($(12))
    r241_row_values = tl.load($(port_candidate_vmasked_fill_10) + ((((r241_z[:, None] / $(48)) % $(8)) * $(48)) + (((r241_z[:, None] / $(12)) % $(4)) * $(12)) + (r241_lane[None, :] % $(12))), dtype=tl.float32)
    r241_maximum = tl.max(r241_row_values, axis=1, keep_dims=true)
    r241_weights = tl.exp(r241_row_values - r241_maximum)
    r241_total = tl.sum(r241_weights, axis=1)
    r241_maximum = tl.max(r241_row_values, axis=1)
    r241_value = tl.exp(tl.load($(port_candidate_vmasked_fill_10) + ((((r241_z / $(48)) % $(8)) * $(48)) + (((r241_z / $(12)) % $(4)) * $(12)) + (r241_z % $(12))), dtype=tl.float32) - r241_maximum) / r241_total
    r241_value = r241_value.to(tl.float32)
    r241_value = tl.broadcast_to(r241_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_10) + r241_z, r241_value)
  }

private theorem exact_source (reuse : Bool) : (code 384 reuse).surfaceBody = slice (body reuse) 1295 11 := by
  cases reuse <;> rfl

def evaluate (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) :
    {t : State Word // run (model M) (code n reuse).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 384)
    (in0 : 384 ≤ limits reuse (port_candidate_vmasked_fill_10 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_10 reuse)) :
    Safety.traceSafeList (model M) (limits reuse) (code n reuse).surfaceBody s := by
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1295 11) s t := by
  let t := evaluate M 384 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 384 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1295

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1273
