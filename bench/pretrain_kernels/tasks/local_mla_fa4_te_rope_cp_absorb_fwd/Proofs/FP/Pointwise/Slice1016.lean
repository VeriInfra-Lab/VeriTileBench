import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1016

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


namespace At1016

private def port_candidate_vadd_23 (reuse : Bool) : RegionName := "candidate_vadd_23"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_23 := port_candidate_vadd_23 reuse
  triton {
    r189_z = tl.arange($(n))
    r189_value = (tl.cast(r189_z, tl.int64) + tl.full([], $(8), dtype=tl.int64))
    r189_value = tl.broadcast_to(r189_value, [$(n)])
    tl.store($(port_candidate_vadd_23) + r189_z, r189_value)
  }

private theorem exact_source (reuse : Bool) : (code 4 reuse).surfaceBody = slice (body reuse) 1016 4 := by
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
     (out : n ≤ limits reuse (port_candidate_vadd_23 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1016 4) s t := by
  let t := evaluate M 4 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1016

namespace At1020

private def port_candidate_vadd_23 (reuse : Bool) : RegionName := "candidate_vadd_23"
private def port_candidate_vsub_16 (reuse : Bool) : RegionName := "candidate_vsub_16"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_23 := port_candidate_vadd_23 reuse
  let port_candidate_vsub_16 := port_candidate_vsub_16 reuse
  triton {
    r190_z = tl.arange($(n))
    r190_value = (tl.load($(port_candidate_vadd_23) + r190_z, dtype=tl.int64) - tl.full([], $(4), dtype=tl.int64))
    r190_value = tl.broadcast_to(r190_value, [$(n)])
    tl.store($(port_candidate_vsub_16) + r190_z, r190_value)
  }

private theorem exact_source (reuse : Bool) : (code 4 reuse).surfaceBody = slice (body reuse) 1020 4 := by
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
    (in0 : 4 ≤ limits reuse (port_candidate_vadd_23 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_16 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1020 4) s t := by
  let t := evaluate M 4 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1020

namespace At1024

private def port_candidate_vsub_16 (reuse : Bool) : RegionName := "candidate_vsub_16"
private def port_candidate_vgt_7 (reuse : Bool) : RegionName := "candidate_vgt_7"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_16 := port_candidate_vsub_16 reuse
  let port_candidate_vgt_7 := port_candidate_vgt_7 reuse
  triton {
    r191_z = tl.arange($(n))
    r191_value = (tl.cast((r191_z % $(8)), tl.int64) > tl.load($(port_candidate_vsub_16) + ((r191_z / $(8)) % $(4)), dtype=tl.int64))
    r191_value = tl.broadcast_to(r191_value, [$(n)])
    tl.store($(port_candidate_vgt_7) + r191_z, r191_value)
  }

private theorem exact_source (reuse : Bool) : (code 32 reuse).surfaceBody = slice (body reuse) 1024 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 32)
    (in0 : 4 ≤ limits reuse (port_candidate_vsub_16 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_7 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1024 4) s t := by
  let t := evaluate M 32 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 32 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1024

namespace At1028

private def port_candidate_vgt_7 (reuse : Bool) : RegionName := "candidate_vgt_7"
private def port_candidate_vmul_30 (reuse : Bool) : RegionName := "candidate_vmul_30"
private def port_candidate_vmasked_fill_7 (reuse : Bool) : RegionName := "candidate_vmasked_fill_7"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_7 := port_candidate_vgt_7 reuse
  let port_candidate_vmul_30 := port_candidate_vmul_30 reuse
  let port_candidate_vmasked_fill_7 := port_candidate_vmasked_fill_7 reuse
  triton {
    r192_z = tl.arange($(n))
    r192_value = tl.where(tl.load($(port_candidate_vgt_7) + ((((r192_z / $(8)) % $(4)) * $(8)) + (r192_z % $(8))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_30) + ((((r192_z / $(32)) % $(8)) * $(32)) + (((r192_z / $(8)) % $(4)) * $(8)) + (r192_z % $(8))), dtype=tl.float32))
    r192_value = r192_value.to(tl.float32)
    r192_value = tl.broadcast_to(r192_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_7) + r192_z, r192_value)
  }

private theorem exact_source (reuse : Bool) : (code 256 reuse).surfaceBody = slice (body reuse) 1028 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 256)
    (in0 : 32 ≤ limits reuse (port_candidate_vgt_7 reuse)) (in1 : 256 ≤ limits reuse (port_candidate_vmul_30 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_7 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1028 5) s t := by
  let t := evaluate M 256 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 256 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1028

namespace At1033

private def port_candidate_vmasked_fill_7 (reuse : Bool) : RegionName := "candidate_vmasked_fill_7"
private def port_candidate_vsoftmax_7 (reuse : Bool) : RegionName := "candidate_vsoftmax_7"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_7 := port_candidate_vmasked_fill_7 reuse
  let port_candidate_vsoftmax_7 := port_candidate_vsoftmax_7 reuse
  triton {
    r193_z = tl.arange($(n))
    r193_lane = tl.arange($(8))
    r193_row_values = tl.load($(port_candidate_vmasked_fill_7) + ((((r193_z[:, None] / $(32)) % $(8)) * $(32)) + (((r193_z[:, None] / $(8)) % $(4)) * $(8)) + (r193_lane[None, :] % $(8))), dtype=tl.float32)
    r193_maximum = tl.max(r193_row_values, axis=1, keep_dims=true)
    r193_weights = tl.exp(r193_row_values - r193_maximum)
    r193_total = tl.sum(r193_weights, axis=1)
    r193_maximum = tl.max(r193_row_values, axis=1)
    r193_value = tl.exp(tl.load($(port_candidate_vmasked_fill_7) + ((((r193_z / $(32)) % $(8)) * $(32)) + (((r193_z / $(8)) % $(4)) * $(8)) + (r193_z % $(8))), dtype=tl.float32) - r193_maximum) / r193_total
    r193_value = r193_value.to(tl.float32)
    r193_value = tl.broadcast_to(r193_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_7) + r193_z, r193_value)
  }

private theorem exact_source (reuse : Bool) : (code 256 reuse).surfaceBody = slice (body reuse) 1033 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 256)
    (in0 : 256 ≤ limits reuse (port_candidate_vmasked_fill_7 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_7 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1033 11) s t := by
  let t := evaluate M 256 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 256 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1033

namespace At1044

private def port_candidate_vsoftmax_7 (reuse : Bool) : RegionName := "candidate_vsoftmax_7"
private def port_candidate_vto_copy_68 (reuse : Bool) : RegionName := "candidate_vto_copy_68"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_7 := port_candidate_vsoftmax_7 reuse
  let port_candidate_vto_copy_68 := port_candidate_vto_copy_68 reuse
  triton {
    r194_z = tl.arange($(n))
    r194_value = tl.load($(port_candidate_vsoftmax_7) + ((((r194_z / $(32)) % $(8)) * $(32)) + (((r194_z / $(8)) % $(4)) * $(8)) + (r194_z % $(8))), dtype=tl.float32)
    r194_value = r194_value.to(tl.bfloat16)
    r194_value = tl.broadcast_to(r194_value, [$(n)])
    tl.store($(port_candidate_vto_copy_68) + r194_z, r194_value)
  }

private theorem exact_source (reuse : Bool) : (code 256 reuse).surfaceBody = slice (body reuse) 1044 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 256)
    (in0 : 256 ≤ limits reuse (port_candidate_vsoftmax_7 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_68 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1044 5) s t := by
  let t := evaluate M 256 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 256 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1044

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1016
