import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1356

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


namespace At1356

private def port_candidate_vadd_30 (reuse : Bool) : RegionName := "candidate_vadd_30"
private def port_candidate_vmul_34 (reuse : Bool) : RegionName := "candidate_vmul_34"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_30 := port_candidate_vadd_30 reuse
  let port_candidate_vmul_34 := port_candidate_vmul_34 reuse
  triton {
    r251_z = tl.arange($(n))
    r251_value = (tl.load($(port_candidate_vadd_30) + ((((r251_z / $(768)) % $(8)) * $(768)) + (((r251_z / $(48)) % $(16)) * $(48)) + (r251_z % $(48))), dtype=tl.float32) * 0.07216878364870322)
    r251_value = r251_value.to(tl.float32)
    r251_value = tl.broadcast_to(r251_value, [$(n)])
    tl.store($(port_candidate_vmul_34) + r251_z, r251_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 1356 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 6144)
    (in0 : 6144 ≤ limits reuse (port_candidate_vadd_30 reuse)) (out : n ≤ limits reuse (port_candidate_vmul_34 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1356 5) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1356

namespace At1361

private def port_candidate_vadd_31 (reuse : Bool) : RegionName := "candidate_vadd_31"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_31 := port_candidate_vadd_31 reuse
  triton {
    r252_z = tl.arange($(n))
    r252_value = (tl.cast(r252_z, tl.int64) + tl.full([], $(48), dtype=tl.int64))
    r252_value = tl.broadcast_to(r252_value, [$(n)])
    tl.store($(port_candidate_vadd_31) + r252_z, r252_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 1361 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 16)
     (out : n ≤ limits reuse (port_candidate_vadd_31 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1361 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1361

namespace At1365

private def port_candidate_vadd_31 (reuse : Bool) : RegionName := "candidate_vadd_31"
private def port_candidate_vsub_20 (reuse : Bool) : RegionName := "candidate_vsub_20"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_31 := port_candidate_vadd_31 reuse
  let port_candidate_vsub_20 := port_candidate_vsub_20 reuse
  triton {
    r253_z = tl.arange($(n))
    r253_value = (tl.load($(port_candidate_vadd_31) + r253_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r253_value = tl.broadcast_to(r253_value, [$(n)])
    tl.store($(port_candidate_vsub_20) + r253_z, r253_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 1365 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 16)
    (in0 : 16 ≤ limits reuse (port_candidate_vadd_31 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_20 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1365 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1365

namespace At1369

private def port_candidate_vsub_20 (reuse : Bool) : RegionName := "candidate_vsub_20"
private def port_candidate_vgt_11 (reuse : Bool) : RegionName := "candidate_vgt_11"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_20 := port_candidate_vsub_20 reuse
  let port_candidate_vgt_11 := port_candidate_vgt_11 reuse
  triton {
    r254_z = tl.arange($(n))
    r254_value = (tl.cast((r254_z % $(48)), tl.int64) > tl.load($(port_candidate_vsub_20) + ((r254_z / $(48)) % $(16)), dtype=tl.int64))
    r254_value = tl.broadcast_to(r254_value, [$(n)])
    tl.store($(port_candidate_vgt_11) + r254_z, r254_value)
  }

private theorem exact_source (reuse : Bool) : (code 768 reuse).surfaceBody = slice (body reuse) 1369 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 768)
    (in0 : 16 ≤ limits reuse (port_candidate_vsub_20 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_11 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1369 4) s t := by
  let t := evaluate M 768 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 768 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1369

namespace At1373

private def port_candidate_vgt_11 (reuse : Bool) : RegionName := "candidate_vgt_11"
private def port_candidate_vmul_34 (reuse : Bool) : RegionName := "candidate_vmul_34"
private def port_candidate_vmasked_fill_11 (reuse : Bool) : RegionName := "candidate_vmasked_fill_11"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_11 := port_candidate_vgt_11 reuse
  let port_candidate_vmul_34 := port_candidate_vmul_34 reuse
  let port_candidate_vmasked_fill_11 := port_candidate_vmasked_fill_11 reuse
  triton {
    r255_z = tl.arange($(n))
    r255_value = tl.where(tl.load($(port_candidate_vgt_11) + ((((r255_z / $(48)) % $(16)) * $(48)) + (r255_z % $(48))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_34) + ((((r255_z / $(768)) % $(8)) * $(768)) + (((r255_z / $(48)) % $(16)) * $(48)) + (r255_z % $(48))), dtype=tl.float32))
    r255_value = r255_value.to(tl.float32)
    r255_value = tl.broadcast_to(r255_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_11) + r255_z, r255_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 1373 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 6144)
    (in0 : 768 ≤ limits reuse (port_candidate_vgt_11 reuse)) (in1 : 6144 ≤ limits reuse (port_candidate_vmul_34 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_11 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1373 5) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1373

namespace At1378

private def port_candidate_vmasked_fill_11 (reuse : Bool) : RegionName := "candidate_vmasked_fill_11"
private def port_candidate_vsoftmax_11 (reuse : Bool) : RegionName := "candidate_vsoftmax_11"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_11 := port_candidate_vmasked_fill_11 reuse
  let port_candidate_vsoftmax_11 := port_candidate_vsoftmax_11 reuse
  triton {
    r256_z = tl.arange($(n))
    r256_lane = tl.arange($(48))
    r256_row_values = tl.load($(port_candidate_vmasked_fill_11) + ((((r256_z[:, None] / $(768)) % $(8)) * $(768)) + (((r256_z[:, None] / $(48)) % $(16)) * $(48)) + (r256_lane[None, :] % $(48))), dtype=tl.float32)
    r256_maximum = tl.max(r256_row_values, axis=1, keep_dims=true)
    r256_weights = tl.exp(r256_row_values - r256_maximum)
    r256_total = tl.sum(r256_weights, axis=1)
    r256_maximum = tl.max(r256_row_values, axis=1)
    r256_value = tl.exp(tl.load($(port_candidate_vmasked_fill_11) + ((((r256_z / $(768)) % $(8)) * $(768)) + (((r256_z / $(48)) % $(16)) * $(48)) + (r256_z % $(48))), dtype=tl.float32) - r256_maximum) / r256_total
    r256_value = r256_value.to(tl.float32)
    r256_value = tl.broadcast_to(r256_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_11) + r256_z, r256_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 1378 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 6144)
    (in0 : 6144 ≤ limits reuse (port_candidate_vmasked_fill_11 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_11 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1378 11) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1378

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1356
