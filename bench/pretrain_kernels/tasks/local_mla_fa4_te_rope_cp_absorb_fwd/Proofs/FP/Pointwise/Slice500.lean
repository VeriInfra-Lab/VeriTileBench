import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice500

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


namespace At500

private def port_candidate_vsub_10 (reuse : Bool) : RegionName := "candidate_vsub_10"
private def port_candidate_vgt_1 (reuse : Bool) : RegionName := "candidate_vgt_1"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_10 := port_candidate_vsub_10 reuse
  let port_candidate_vgt_1 := port_candidate_vgt_1 reuse
  triton {
    r95_z = tl.arange($(n))
    r95_value = (tl.cast((r95_z % $(4)), tl.int64) > tl.load($(port_candidate_vsub_10) + ((r95_z / $(4)) % $(4)), dtype=tl.int64))
    r95_value = tl.broadcast_to(r95_value, [$(n)])
    tl.store($(port_candidate_vgt_1) + r95_z, r95_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 500 4 := by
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
    (in0 : 4 ≤ limits reuse (port_candidate_vsub_10 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_1 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 500 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At500

namespace At504

private def port_candidate_vgt_1 (reuse : Bool) : RegionName := "candidate_vgt_1"
private def port_candidate_vmul_24 (reuse : Bool) : RegionName := "candidate_vmul_24"
private def port_candidate_vmasked_fill_1 (reuse : Bool) : RegionName := "candidate_vmasked_fill_1"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_1 := port_candidate_vgt_1 reuse
  let port_candidate_vmul_24 := port_candidate_vmul_24 reuse
  let port_candidate_vmasked_fill_1 := port_candidate_vmasked_fill_1 reuse
  triton {
    r96_z = tl.arange($(n))
    r96_value = tl.where(tl.load($(port_candidate_vgt_1) + ((((r96_z / $(4)) % $(4)) * $(4)) + (r96_z % $(4))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_24) + ((((r96_z / $(16)) % $(8)) * $(16)) + (((r96_z / $(4)) % $(4)) * $(4)) + (r96_z % $(4))), dtype=tl.float32))
    r96_value = r96_value.to(tl.float32)
    r96_value = tl.broadcast_to(r96_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_1) + r96_z, r96_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 reuse).surfaceBody = slice (body reuse) 504 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 128)
    (in0 : 16 ≤ limits reuse (port_candidate_vgt_1 reuse)) (in1 : 128 ≤ limits reuse (port_candidate_vmul_24 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_1 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 504 5) s t := by
  let t := evaluate M 128 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 128 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At504

namespace At509

private def port_candidate_vmasked_fill_1 (reuse : Bool) : RegionName := "candidate_vmasked_fill_1"
private def port_candidate_vsoftmax_1 (reuse : Bool) : RegionName := "candidate_vsoftmax_1"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_1 := port_candidate_vmasked_fill_1 reuse
  let port_candidate_vsoftmax_1 := port_candidate_vsoftmax_1 reuse
  triton {
    r97_z = tl.arange($(n))
    r97_lane = tl.arange($(4))
    r97_row_values = tl.load($(port_candidate_vmasked_fill_1) + ((((r97_z[:, None] / $(16)) % $(8)) * $(16)) + (((r97_z[:, None] / $(4)) % $(4)) * $(4)) + (r97_lane[None, :] % $(4))), dtype=tl.float32)
    r97_maximum = tl.max(r97_row_values, axis=1, keep_dims=true)
    r97_weights = tl.exp(r97_row_values - r97_maximum)
    r97_total = tl.sum(r97_weights, axis=1)
    r97_maximum = tl.max(r97_row_values, axis=1)
    r97_value = tl.exp(tl.load($(port_candidate_vmasked_fill_1) + ((((r97_z / $(16)) % $(8)) * $(16)) + (((r97_z / $(4)) % $(4)) * $(4)) + (r97_z % $(4))), dtype=tl.float32) - r97_maximum) / r97_total
    r97_value = r97_value.to(tl.float32)
    r97_value = tl.broadcast_to(r97_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_1) + r97_z, r97_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 reuse).surfaceBody = slice (body reuse) 509 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 128)
    (in0 : 128 ≤ limits reuse (port_candidate_vmasked_fill_1 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_1 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 509 11) s t := by
  let t := evaluate M 128 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 128 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At509

namespace At520

private def port_candidate_vsoftmax_1 (reuse : Bool) : RegionName := "candidate_vsoftmax_1"
private def port_candidate_vto_copy_38 (reuse : Bool) : RegionName := "candidate_vto_copy_38"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_1 := port_candidate_vsoftmax_1 reuse
  let port_candidate_vto_copy_38 := port_candidate_vto_copy_38 reuse
  triton {
    r98_z = tl.arange($(n))
    r98_value = tl.load($(port_candidate_vsoftmax_1) + ((((r98_z / $(16)) % $(8)) * $(16)) + (((r98_z / $(4)) % $(4)) * $(4)) + (r98_z % $(4))), dtype=tl.float32)
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(n)])
    tl.store($(port_candidate_vto_copy_38) + r98_z, r98_value)
  }

private theorem exact_source (reuse : Bool) : (code 128 reuse).surfaceBody = slice (body reuse) 520 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 128)
    (in0 : 128 ≤ limits reuse (port_candidate_vsoftmax_1 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_38 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 520 5) s t := by
  let t := evaluate M 128 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 128 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At520

namespace At533

private def port_candidate_vadd_6 (reuse : Bool) : RegionName := "candidate_vadd_6"
private def port_candidate_vto_copy_39 (reuse : Bool) : RegionName := "candidate_vto_copy_39"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_6 := port_candidate_vadd_6 reuse
  let port_candidate_vto_copy_39 := port_candidate_vto_copy_39 reuse
  triton {
    r100_z = tl.arange($(n))
    r100_value = tl.load($(port_candidate_vadd_6) + ((((r100_z / $(64)) % $(16)) * $(512)) + (((r100_z / $(1024)) % $(8)) * $(64)) + (r100_z % $(64)) + $(8192)), dtype=tl.bfloat16)
    r100_value = r100_value.to(tl.float32)
    r100_value = tl.broadcast_to(r100_value, [$(n)])
    tl.store($(port_candidate_vto_copy_39) + r100_z, r100_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 533 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 8192)
    (in0 : 65536 ≤ limits reuse (port_candidate_vadd_6 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_39 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 533 5) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At533

namespace At538

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_40 (reuse : Bool) : RegionName := "candidate_vto_copy_40"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_40 := port_candidate_vto_copy_40 reuse
  triton {
    r101_z = tl.arange($(n))
    r101_value = tl.load($(port_candidate_vindex_2) + ((((r101_z / $(64)) % $(16)) * $(576)) + (r101_z % $(64)) + $(37376)), dtype=tl.bfloat16)
    r101_value = r101_value.to(tl.float32)
    r101_value = tl.broadcast_to(r101_value, [$(n)])
    tl.store($(port_candidate_vto_copy_40) + r101_z, r101_value)
  }

private theorem exact_source (reuse : Bool) : (code 1024 reuse).surfaceBody = slice (body reuse) 538 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 1024)
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_40 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 538 5) s t := by
  let t := evaluate M 1024 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 1024 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At538

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice500
