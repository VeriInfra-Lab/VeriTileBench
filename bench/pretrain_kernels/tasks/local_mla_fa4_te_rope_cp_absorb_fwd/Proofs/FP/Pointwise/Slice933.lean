import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice933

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


namespace At933

private def port_candidate_vadd_21 (reuse : Bool) : RegionName := "candidate_vadd_21"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_21 := port_candidate_vadd_21 reuse
  triton {
    r174_z = tl.arange($(n))
    r174_value = (tl.cast(r174_z, tl.int64) + tl.full([], $(24), dtype=tl.int64))
    r174_value = tl.broadcast_to(r174_value, [$(n)])
    tl.store($(port_candidate_vadd_21) + r174_z, r174_value)
  }

private theorem exact_source (reuse : Bool) : (code 12 reuse).surfaceBody = slice (body reuse) 933 4 := by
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
     (out : n ≤ limits reuse (port_candidate_vadd_21 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 933 4) s t := by
  let t := evaluate M 12 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 12 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At933

namespace At937

private def port_candidate_vadd_21 (reuse : Bool) : RegionName := "candidate_vadd_21"
private def port_candidate_vsub_15 (reuse : Bool) : RegionName := "candidate_vsub_15"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_21 := port_candidate_vadd_21 reuse
  let port_candidate_vsub_15 := port_candidate_vsub_15 reuse
  triton {
    r175_z = tl.arange($(n))
    r175_value = (tl.load($(port_candidate_vadd_21) + r175_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r175_value = tl.broadcast_to(r175_value, [$(n)])
    tl.store($(port_candidate_vsub_15) + r175_z, r175_value)
  }

private theorem exact_source (reuse : Bool) : (code 12 reuse).surfaceBody = slice (body reuse) 937 4 := by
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
    (in0 : 12 ≤ limits reuse (port_candidate_vadd_21 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_15 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 937 4) s t := by
  let t := evaluate M 12 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 12 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At937

namespace At941

private def port_candidate_vsub_15 (reuse : Bool) : RegionName := "candidate_vsub_15"
private def port_candidate_vgt_6 (reuse : Bool) : RegionName := "candidate_vgt_6"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_15 := port_candidate_vsub_15 reuse
  let port_candidate_vgt_6 := port_candidate_vgt_6 reuse
  triton {
    r176_z = tl.arange($(n))
    r176_value = (tl.cast((r176_z % $(24)), tl.int64) > tl.load($(port_candidate_vsub_15) + ((r176_z / $(24)) % $(12)), dtype=tl.int64))
    r176_value = tl.broadcast_to(r176_value, [$(n)])
    tl.store($(port_candidate_vgt_6) + r176_z, r176_value)
  }

private theorem exact_source (reuse : Bool) : (code 288 reuse).surfaceBody = slice (body reuse) 941 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 288)
    (in0 : 12 ≤ limits reuse (port_candidate_vsub_15 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_6 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 941 4) s t := by
  let t := evaluate M 288 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 288 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At941

namespace At945

private def port_candidate_vgt_6 (reuse : Bool) : RegionName := "candidate_vgt_6"
private def port_candidate_vmul_29 (reuse : Bool) : RegionName := "candidate_vmul_29"
private def port_candidate_vmasked_fill_6 (reuse : Bool) : RegionName := "candidate_vmasked_fill_6"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_6 := port_candidate_vgt_6 reuse
  let port_candidate_vmul_29 := port_candidate_vmul_29 reuse
  let port_candidate_vmasked_fill_6 := port_candidate_vmasked_fill_6 reuse
  triton {
    r177_z = tl.arange($(n))
    r177_value = tl.where(tl.load($(port_candidate_vgt_6) + ((((r177_z / $(24)) % $(12)) * $(24)) + (r177_z % $(24))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_29) + ((((r177_z / $(288)) % $(8)) * $(288)) + (((r177_z / $(24)) % $(12)) * $(24)) + (r177_z % $(24))), dtype=tl.float32))
    r177_value = r177_value.to(tl.float32)
    r177_value = tl.broadcast_to(r177_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_6) + r177_z, r177_value)
  }

private theorem exact_source (reuse : Bool) : (code 2304 reuse).surfaceBody = slice (body reuse) 945 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 2304)
    (in0 : 288 ≤ limits reuse (port_candidate_vgt_6 reuse)) (in1 : 2304 ≤ limits reuse (port_candidate_vmul_29 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_6 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 945 5) s t := by
  let t := evaluate M 2304 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At945

namespace At950

private def port_candidate_vmasked_fill_6 (reuse : Bool) : RegionName := "candidate_vmasked_fill_6"
private def port_candidate_vsoftmax_6 (reuse : Bool) : RegionName := "candidate_vsoftmax_6"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_6 := port_candidate_vmasked_fill_6 reuse
  let port_candidate_vsoftmax_6 := port_candidate_vsoftmax_6 reuse
  triton {
    r178_z = tl.arange($(n))
    r178_lane = tl.arange($(24))
    r178_row_values = tl.load($(port_candidate_vmasked_fill_6) + ((((r178_z[:, None] / $(288)) % $(8)) * $(288)) + (((r178_z[:, None] / $(24)) % $(12)) * $(24)) + (r178_lane[None, :] % $(24))), dtype=tl.float32)
    r178_maximum = tl.max(r178_row_values, axis=1, keep_dims=true)
    r178_weights = tl.exp(r178_row_values - r178_maximum)
    r178_total = tl.sum(r178_weights, axis=1)
    r178_maximum = tl.max(r178_row_values, axis=1)
    r178_value = tl.exp(tl.load($(port_candidate_vmasked_fill_6) + ((((r178_z / $(288)) % $(8)) * $(288)) + (((r178_z / $(24)) % $(12)) * $(24)) + (r178_z % $(24))), dtype=tl.float32) - r178_maximum) / r178_total
    r178_value = r178_value.to(tl.float32)
    r178_value = tl.broadcast_to(r178_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_6) + r178_z, r178_value)
  }

private theorem exact_source (reuse : Bool) : (code 2304 reuse).surfaceBody = slice (body reuse) 950 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 2304)
    (in0 : 2304 ≤ limits reuse (port_candidate_vmasked_fill_6 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_6 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 950 11) s t := by
  let t := evaluate M 2304 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At950

namespace At961

private def port_candidate_vsoftmax_6 (reuse : Bool) : RegionName := "candidate_vsoftmax_6"
private def port_candidate_vto_copy_63 (reuse : Bool) : RegionName := "candidate_vto_copy_63"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_6 := port_candidate_vsoftmax_6 reuse
  let port_candidate_vto_copy_63 := port_candidate_vto_copy_63 reuse
  triton {
    r179_z = tl.arange($(n))
    r179_value = tl.load($(port_candidate_vsoftmax_6) + ((((r179_z / $(288)) % $(8)) * $(288)) + (((r179_z / $(24)) % $(12)) * $(24)) + (r179_z % $(24))), dtype=tl.float32)
    r179_value = r179_value.to(tl.bfloat16)
    r179_value = tl.broadcast_to(r179_value, [$(n)])
    tl.store($(port_candidate_vto_copy_63) + r179_z, r179_value)
  }

private theorem exact_source (reuse : Bool) : (code 2304 reuse).surfaceBody = slice (body reuse) 961 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 2304)
    (in0 : 2304 ≤ limits reuse (port_candidate_vsoftmax_6 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_63 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 961 5) s t := by
  let t := evaluate M 2304 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At961

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice933
