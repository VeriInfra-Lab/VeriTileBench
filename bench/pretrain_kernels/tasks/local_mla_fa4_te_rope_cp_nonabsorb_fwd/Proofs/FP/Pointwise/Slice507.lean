import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice507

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


namespace At507

private def port_candidate_vbmm_8  : RegionName := "candidate_vbmm_8"
private def port_candidate_vmul_25  : RegionName := "candidate_vmul_25"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_8 := port_candidate_vbmm_8
  let port_candidate_vmul_25 := port_candidate_vmul_25
  triton {
    r98_z = tl.arange($(n))
    r98_value = (tl.load($(port_candidate_vbmm_8) + ((((r98_z / $(256)) % $(8)) * $(256)) + (((r98_z / $(16)) % $(16)) * $(16)) + (r98_z % $(16))), dtype=tl.float32) * 0.07216878364870322)
    r98_value = r98_value.to(tl.float32)
    r98_value = tl.broadcast_to(r98_value, [$(n)])
    tl.store($(port_candidate_vmul_25) + r98_z, r98_value)
  }

private theorem exact_source  : (code 2048).surfaceBody = slice body 507 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2048)
    (in0 : 2048 ≤ limits (port_candidate_vbmm_8)) (out : n ≤ limits (port_candidate_vmul_25)) :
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
    ∃ t, Trace (model M) limits (slice body 507 5) s t := by
  let t := evaluate M 2048 s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At507

namespace At512

private def port_candidate_vadd_10  : RegionName := "candidate_vadd_10"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_10 := port_candidate_vadd_10
  triton {
    r99_z = tl.arange($(n))
    r99_value = (tl.cast(r99_z, tl.int64) + tl.full([], $(16), dtype=tl.int64))
    r99_value = tl.broadcast_to(r99_value, [$(n)])
    tl.store($(port_candidate_vadd_10) + r99_z, r99_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 512 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 16)
     (out : n ≤ limits (port_candidate_vadd_10)) :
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
    ∃ t, Trace (model M) limits (slice body 512 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At512

namespace At516

private def port_candidate_vadd_10  : RegionName := "candidate_vadd_10"
private def port_candidate_vsub_11  : RegionName := "candidate_vsub_11"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_10 := port_candidate_vadd_10
  let port_candidate_vsub_11 := port_candidate_vsub_11
  triton {
    r100_z = tl.arange($(n))
    r100_value = (tl.load($(port_candidate_vadd_10) + r100_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r100_value = tl.broadcast_to(r100_value, [$(n)])
    tl.store($(port_candidate_vsub_11) + r100_z, r100_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 516 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 16)
    (in0 : 16 ≤ limits (port_candidate_vadd_10)) (out : n ≤ limits (port_candidate_vsub_11)) :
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
    ∃ t, Trace (model M) limits (slice body 516 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At516

namespace At520

private def port_candidate_vsub_11  : RegionName := "candidate_vsub_11"
private def port_candidate_vgt_2  : RegionName := "candidate_vgt_2"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_11 := port_candidate_vsub_11
  let port_candidate_vgt_2 := port_candidate_vgt_2
  triton {
    r101_z = tl.arange($(n))
    r101_value = (tl.cast((r101_z % $(16)), tl.int64) > tl.load($(port_candidate_vsub_11) + ((r101_z / $(16)) % $(16)), dtype=tl.int64))
    r101_value = tl.broadcast_to(r101_value, [$(n)])
    tl.store($(port_candidate_vgt_2) + r101_z, r101_value)
  }

private theorem exact_source  : (code 256).surfaceBody = slice body 520 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 256)
    (in0 : 16 ≤ limits (port_candidate_vsub_11)) (out : n ≤ limits (port_candidate_vgt_2)) :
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
    ∃ t, Trace (model M) limits (slice body 520 4) s t := by
  let t := evaluate M 256 s
  exact ⟨t.val, pin ⟨t.property, safe M 256 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At520

namespace At524

private def port_candidate_vgt_2  : RegionName := "candidate_vgt_2"
private def port_candidate_vmul_25  : RegionName := "candidate_vmul_25"
private def port_candidate_vmasked_fill_2  : RegionName := "candidate_vmasked_fill_2"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_2 := port_candidate_vgt_2
  let port_candidate_vmul_25 := port_candidate_vmul_25
  let port_candidate_vmasked_fill_2 := port_candidate_vmasked_fill_2
  triton {
    r102_z = tl.arange($(n))
    r102_value = tl.where(tl.load($(port_candidate_vgt_2) + ((((r102_z / $(16)) % $(16)) * $(16)) + (r102_z % $(16))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_25) + ((((r102_z / $(256)) % $(8)) * $(256)) + (((r102_z / $(16)) % $(16)) * $(16)) + (r102_z % $(16))), dtype=tl.float32))
    r102_value = r102_value.to(tl.float32)
    r102_value = tl.broadcast_to(r102_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_2) + r102_z, r102_value)
  }

private theorem exact_source  : (code 2048).surfaceBody = slice body 524 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2048)
    (in0 : 256 ≤ limits (port_candidate_vgt_2)) (in1 : 2048 ≤ limits (port_candidate_vmul_25)) (out : n ≤ limits (port_candidate_vmasked_fill_2)) :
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
    ∃ t, Trace (model M) limits (slice body 524 5) s t := by
  let t := evaluate M 2048 s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At524

namespace At529

private def port_candidate_vmasked_fill_2  : RegionName := "candidate_vmasked_fill_2"
private def port_candidate_vsoftmax_2  : RegionName := "candidate_vsoftmax_2"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_2 := port_candidate_vmasked_fill_2
  let port_candidate_vsoftmax_2 := port_candidate_vsoftmax_2
  triton {
    r103_z = tl.arange($(n))
    r103_lane = tl.arange($(16))
    r103_row_values = tl.load($(port_candidate_vmasked_fill_2) + ((((r103_z[:, None] / $(256)) % $(8)) * $(256)) + (((r103_z[:, None] / $(16)) % $(16)) * $(16)) + (r103_lane[None, :] % $(16))), dtype=tl.float32)
    r103_maximum = tl.max(r103_row_values, axis=1, keep_dims=true)
    r103_weights = tl.exp(r103_row_values - r103_maximum)
    r103_total = tl.sum(r103_weights, axis=1)
    r103_maximum = tl.max(r103_row_values, axis=1)
    r103_value = tl.exp(tl.load($(port_candidate_vmasked_fill_2) + ((((r103_z / $(256)) % $(8)) * $(256)) + (((r103_z / $(16)) % $(16)) * $(16)) + (r103_z % $(16))), dtype=tl.float32) - r103_maximum) / r103_total
    r103_value = r103_value.to(tl.float32)
    r103_value = tl.broadcast_to(r103_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_2) + r103_z, r103_value)
  }

private theorem exact_source  : (code 2048).surfaceBody = slice body 529 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2048)
    (in0 : 2048 ≤ limits (port_candidate_vmasked_fill_2)) (out : n ≤ limits (port_candidate_vsoftmax_2)) :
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
    ∃ t, Trace (model M) limits (slice body 529 11) s t := by
  let t := evaluate M 2048 s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At529

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice507
