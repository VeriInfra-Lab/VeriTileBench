import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1190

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


namespace At1190

private def port_candidate_vadd_26 (reuse : Bool) : RegionName := "candidate_vadd_26"
private def port_candidate_vmul_32 (reuse : Bool) : RegionName := "candidate_vmul_32"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_26 := port_candidate_vadd_26 reuse
  let port_candidate_vmul_32 := port_candidate_vmul_32 reuse
  triton {
    r221_z = tl.arange($(n))
    r221_value = (tl.load($(port_candidate_vadd_26) + ((((r221_z / $(432)) % $(8)) * $(432)) + (((r221_z / $(36)) % $(12)) * $(36)) + (r221_z % $(36))), dtype=tl.float32) * 0.07216878364870322)
    r221_value = r221_value.to(tl.float32)
    r221_value = tl.broadcast_to(r221_value, [$(n)])
    tl.store($(port_candidate_vmul_32) + r221_z, r221_value)
  }

private theorem exact_source (reuse : Bool) : (code 3456 reuse).surfaceBody = slice (body reuse) 1190 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 3456)
    (in0 : 3456 ≤ limits reuse (port_candidate_vadd_26 reuse)) (out : n ≤ limits reuse (port_candidate_vmul_32 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1190 5) s t := by
  let t := evaluate M 3456 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1190

namespace At1195

private def port_candidate_vadd_27 (reuse : Bool) : RegionName := "candidate_vadd_27"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_27 := port_candidate_vadd_27 reuse
  triton {
    r222_z = tl.arange($(n))
    r222_value = (tl.cast(r222_z, tl.int64) + tl.full([], $(36), dtype=tl.int64))
    r222_value = tl.broadcast_to(r222_value, [$(n)])
    tl.store($(port_candidate_vadd_27) + r222_z, r222_value)
  }

private theorem exact_source (reuse : Bool) : (code 12 reuse).surfaceBody = slice (body reuse) 1195 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 12)
     (out : n ≤ limits reuse (port_candidate_vadd_27 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1195 4) s t := by
  let t := evaluate M 12 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 12 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1195

namespace At1199

private def port_candidate_vadd_27 (reuse : Bool) : RegionName := "candidate_vadd_27"
private def port_candidate_vsub_18 (reuse : Bool) : RegionName := "candidate_vsub_18"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_27 := port_candidate_vadd_27 reuse
  let port_candidate_vsub_18 := port_candidate_vsub_18 reuse
  triton {
    r223_z = tl.arange($(n))
    r223_value = (tl.load($(port_candidate_vadd_27) + r223_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r223_value = tl.broadcast_to(r223_value, [$(n)])
    tl.store($(port_candidate_vsub_18) + r223_z, r223_value)
  }

private theorem exact_source (reuse : Bool) : (code 12 reuse).surfaceBody = slice (body reuse) 1199 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 12)
    (in0 : 12 ≤ limits reuse (port_candidate_vadd_27 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_18 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1199 4) s t := by
  let t := evaluate M 12 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 12 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1199

namespace At1203

private def port_candidate_vsub_18 (reuse : Bool) : RegionName := "candidate_vsub_18"
private def port_candidate_vgt_9 (reuse : Bool) : RegionName := "candidate_vgt_9"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_18 := port_candidate_vsub_18 reuse
  let port_candidate_vgt_9 := port_candidate_vgt_9 reuse
  triton {
    r224_z = tl.arange($(n))
    r224_value = (tl.cast((r224_z % $(36)), tl.int64) > tl.load($(port_candidate_vsub_18) + ((r224_z / $(36)) % $(12)), dtype=tl.int64))
    r224_value = tl.broadcast_to(r224_value, [$(n)])
    tl.store($(port_candidate_vgt_9) + r224_z, r224_value)
  }

private theorem exact_source (reuse : Bool) : (code 432 reuse).surfaceBody = slice (body reuse) 1203 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 432)
    (in0 : 12 ≤ limits reuse (port_candidate_vsub_18 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_9 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1203 4) s t := by
  let t := evaluate M 432 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 432 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1203

namespace At1207

private def port_candidate_vgt_9 (reuse : Bool) : RegionName := "candidate_vgt_9"
private def port_candidate_vmul_32 (reuse : Bool) : RegionName := "candidate_vmul_32"
private def port_candidate_vmasked_fill_9 (reuse : Bool) : RegionName := "candidate_vmasked_fill_9"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_9 := port_candidate_vgt_9 reuse
  let port_candidate_vmul_32 := port_candidate_vmul_32 reuse
  let port_candidate_vmasked_fill_9 := port_candidate_vmasked_fill_9 reuse
  triton {
    r225_z = tl.arange($(n))
    r225_value = tl.where(tl.load($(port_candidate_vgt_9) + ((((r225_z / $(36)) % $(12)) * $(36)) + (r225_z % $(36))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_32) + ((((r225_z / $(432)) % $(8)) * $(432)) + (((r225_z / $(36)) % $(12)) * $(36)) + (r225_z % $(36))), dtype=tl.float32))
    r225_value = r225_value.to(tl.float32)
    r225_value = tl.broadcast_to(r225_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_9) + r225_z, r225_value)
  }

private theorem exact_source (reuse : Bool) : (code 3456 reuse).surfaceBody = slice (body reuse) 1207 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 3456)
    (in0 : 432 ≤ limits reuse (port_candidate_vgt_9 reuse)) (in1 : 3456 ≤ limits reuse (port_candidate_vmul_32 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_9 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1207 5) s t := by
  let t := evaluate M 3456 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1207

namespace At1212

private def port_candidate_vmasked_fill_9 (reuse : Bool) : RegionName := "candidate_vmasked_fill_9"
private def port_candidate_vsoftmax_9 (reuse : Bool) : RegionName := "candidate_vsoftmax_9"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_9 := port_candidate_vmasked_fill_9 reuse
  let port_candidate_vsoftmax_9 := port_candidate_vsoftmax_9 reuse
  triton {
    r226_z = tl.arange($(n))
    r226_lane = tl.arange($(36))
    r226_row_values = tl.load($(port_candidate_vmasked_fill_9) + ((((r226_z[:, None] / $(432)) % $(8)) * $(432)) + (((r226_z[:, None] / $(36)) % $(12)) * $(36)) + (r226_lane[None, :] % $(36))), dtype=tl.float32)
    r226_maximum = tl.max(r226_row_values, axis=1, keep_dims=true)
    r226_weights = tl.exp(r226_row_values - r226_maximum)
    r226_total = tl.sum(r226_weights, axis=1)
    r226_maximum = tl.max(r226_row_values, axis=1)
    r226_value = tl.exp(tl.load($(port_candidate_vmasked_fill_9) + ((((r226_z / $(432)) % $(8)) * $(432)) + (((r226_z / $(36)) % $(12)) * $(36)) + (r226_z % $(36))), dtype=tl.float32) - r226_maximum) / r226_total
    r226_value = r226_value.to(tl.float32)
    r226_value = tl.broadcast_to(r226_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_9) + r226_z, r226_value)
  }

private theorem exact_source (reuse : Bool) : (code 3456 reuse).surfaceBody = slice (body reuse) 1212 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 3456)
    (in0 : 3456 ≤ limits reuse (port_candidate_vmasked_fill_9 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_9 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1212 11) s t := by
  let t := evaluate M 3456 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1212

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1190
