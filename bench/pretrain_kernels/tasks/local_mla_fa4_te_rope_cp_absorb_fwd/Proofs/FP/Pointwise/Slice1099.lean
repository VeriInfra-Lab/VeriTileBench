import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1099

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


namespace At1099

private def port_candidate_vadd_25 (reuse : Bool) : RegionName := "candidate_vadd_25"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_25 := port_candidate_vadd_25 reuse
  triton {
    r204_z = tl.arange($(n))
    r204_value = (tl.cast(r204_z, tl.int64) + tl.full([], $(32), dtype=tl.int64))
    r204_value = tl.broadcast_to(r204_value, [$(n)])
    tl.store($(port_candidate_vadd_25) + r204_z, r204_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 1099 4 := by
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
     (out : n ≤ limits reuse (port_candidate_vadd_25 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1099 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1099

namespace At1103

private def port_candidate_vadd_25 (reuse : Bool) : RegionName := "candidate_vadd_25"
private def port_candidate_vsub_17 (reuse : Bool) : RegionName := "candidate_vsub_17"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_25 := port_candidate_vadd_25 reuse
  let port_candidate_vsub_17 := port_candidate_vsub_17 reuse
  triton {
    r205_z = tl.arange($(n))
    r205_value = (tl.load($(port_candidate_vadd_25) + r205_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r205_value = tl.broadcast_to(r205_value, [$(n)])
    tl.store($(port_candidate_vsub_17) + r205_z, r205_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 1103 4 := by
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
    (in0 : 16 ≤ limits reuse (port_candidate_vadd_25 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_17 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1103 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1103

namespace At1107

private def port_candidate_vsub_17 (reuse : Bool) : RegionName := "candidate_vsub_17"
private def port_candidate_vgt_8 (reuse : Bool) : RegionName := "candidate_vgt_8"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_17 := port_candidate_vsub_17 reuse
  let port_candidate_vgt_8 := port_candidate_vgt_8 reuse
  triton {
    r206_z = tl.arange($(n))
    r206_value = (tl.cast((r206_z % $(32)), tl.int64) > tl.load($(port_candidate_vsub_17) + ((r206_z / $(32)) % $(16)), dtype=tl.int64))
    r206_value = tl.broadcast_to(r206_value, [$(n)])
    tl.store($(port_candidate_vgt_8) + r206_z, r206_value)
  }

private theorem exact_source (reuse : Bool) : (code 512 reuse).surfaceBody = slice (body reuse) 1107 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 512)
    (in0 : 16 ≤ limits reuse (port_candidate_vsub_17 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_8 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1107 4) s t := by
  let t := evaluate M 512 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 512 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1107

namespace At1111

private def port_candidate_vgt_8 (reuse : Bool) : RegionName := "candidate_vgt_8"
private def port_candidate_vmul_31 (reuse : Bool) : RegionName := "candidate_vmul_31"
private def port_candidate_vmasked_fill_8 (reuse : Bool) : RegionName := "candidate_vmasked_fill_8"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_8 := port_candidate_vgt_8 reuse
  let port_candidate_vmul_31 := port_candidate_vmul_31 reuse
  let port_candidate_vmasked_fill_8 := port_candidate_vmasked_fill_8 reuse
  triton {
    r207_z = tl.arange($(n))
    r207_value = tl.where(tl.load($(port_candidate_vgt_8) + ((((r207_z / $(32)) % $(16)) * $(32)) + (r207_z % $(32))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_31) + ((((r207_z / $(512)) % $(8)) * $(512)) + (((r207_z / $(32)) % $(16)) * $(32)) + (r207_z % $(32))), dtype=tl.float32))
    r207_value = r207_value.to(tl.float32)
    r207_value = tl.broadcast_to(r207_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_8) + r207_z, r207_value)
  }

private theorem exact_source (reuse : Bool) : (code 4096 reuse).surfaceBody = slice (body reuse) 1111 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4096)
    (in0 : 512 ≤ limits reuse (port_candidate_vgt_8 reuse)) (in1 : 4096 ≤ limits reuse (port_candidate_vmul_31 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_8 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1111 5) s t := by
  let t := evaluate M 4096 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1111

namespace At1116

private def port_candidate_vmasked_fill_8 (reuse : Bool) : RegionName := "candidate_vmasked_fill_8"
private def port_candidate_vsoftmax_8 (reuse : Bool) : RegionName := "candidate_vsoftmax_8"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_8 := port_candidate_vmasked_fill_8 reuse
  let port_candidate_vsoftmax_8 := port_candidate_vsoftmax_8 reuse
  triton {
    r208_z = tl.arange($(n))
    r208_lane = tl.arange($(32))
    r208_row_values = tl.load($(port_candidate_vmasked_fill_8) + ((((r208_z[:, None] / $(512)) % $(8)) * $(512)) + (((r208_z[:, None] / $(32)) % $(16)) * $(32)) + (r208_lane[None, :] % $(32))), dtype=tl.float32)
    r208_maximum = tl.max(r208_row_values, axis=1, keep_dims=true)
    r208_weights = tl.exp(r208_row_values - r208_maximum)
    r208_total = tl.sum(r208_weights, axis=1)
    r208_maximum = tl.max(r208_row_values, axis=1)
    r208_value = tl.exp(tl.load($(port_candidate_vmasked_fill_8) + ((((r208_z / $(512)) % $(8)) * $(512)) + (((r208_z / $(32)) % $(16)) * $(32)) + (r208_z % $(32))), dtype=tl.float32) - r208_maximum) / r208_total
    r208_value = r208_value.to(tl.float32)
    r208_value = tl.broadcast_to(r208_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_8) + r208_z, r208_value)
  }

private theorem exact_source (reuse : Bool) : (code 4096 reuse).surfaceBody = slice (body reuse) 1116 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4096)
    (in0 : 4096 ≤ limits reuse (port_candidate_vmasked_fill_8 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_8 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1116 11) s t := by
  let t := evaluate M 4096 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1116

namespace At1127

private def port_candidate_vsoftmax_8 (reuse : Bool) : RegionName := "candidate_vsoftmax_8"
private def port_candidate_vto_copy_73 (reuse : Bool) : RegionName := "candidate_vto_copy_73"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_8 := port_candidate_vsoftmax_8 reuse
  let port_candidate_vto_copy_73 := port_candidate_vto_copy_73 reuse
  triton {
    r209_z = tl.arange($(n))
    r209_value = tl.load($(port_candidate_vsoftmax_8) + ((((r209_z / $(512)) % $(8)) * $(512)) + (((r209_z / $(32)) % $(16)) * $(32)) + (r209_z % $(32))), dtype=tl.float32)
    r209_value = r209_value.to(tl.bfloat16)
    r209_value = tl.broadcast_to(r209_value, [$(n)])
    tl.store($(port_candidate_vto_copy_73) + r209_z, r209_value)
  }

private theorem exact_source (reuse : Bool) : (code 4096 reuse).surfaceBody = slice (body reuse) 1127 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4096)
    (in0 : 4096 ≤ limits reuse (port_candidate_vsoftmax_8 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_73 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1127 5) s t := by
  let t := evaluate M 4096 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1127

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1099
