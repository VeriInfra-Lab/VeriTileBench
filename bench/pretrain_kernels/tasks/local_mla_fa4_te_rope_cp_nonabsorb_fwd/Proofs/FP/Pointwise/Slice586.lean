import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice586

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


namespace At586

private def port_candidate_vbmm_12  : RegionName := "candidate_vbmm_12"
private def port_candidate_vmul_26  : RegionName := "candidate_vmul_26"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_12 := port_candidate_vbmm_12
  let port_candidate_vmul_26 := port_candidate_vmul_26
  triton {
    r114_z = tl.arange($(n))
    r114_value = (tl.load($(port_candidate_vbmm_12) + ((((r114_z / $(576)) % $(8)) * $(576)) + (((r114_z / $(48)) % $(12)) * $(48)) + (r114_z % $(48))), dtype=tl.float32) * 0.07216878364870322)
    r114_value = r114_value.to(tl.float32)
    r114_value = tl.broadcast_to(r114_value, [$(n)])
    tl.store($(port_candidate_vmul_26) + r114_z, r114_value)
  }

private theorem exact_source  : (code 4608).surfaceBody = slice body 586 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 4608)
    (in0 : 4608 ≤ limits (port_candidate_vbmm_12)) (out : n ≤ limits (port_candidate_vmul_26)) :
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
    ∃ t, Trace (model M) limits (slice body 586 5) s t := by
  let t := evaluate M 4608 s
  exact ⟨t.val, pin ⟨t.property, safe M 4608 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At586

namespace At591

private def port_candidate_vadd_11  : RegionName := "candidate_vadd_11"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_11 := port_candidate_vadd_11
  triton {
    r115_z = tl.arange($(n))
    r115_value = (tl.cast(r115_z, tl.int64) + tl.full([], $(48), dtype=tl.int64))
    r115_value = tl.broadcast_to(r115_value, [$(n)])
    tl.store($(port_candidate_vadd_11) + r115_z, r115_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 591 4 := by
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
     (out : n ≤ limits (port_candidate_vadd_11)) :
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
    ∃ t, Trace (model M) limits (slice body 591 4) s t := by
  let t := evaluate M 12 s
  exact ⟨t.val, pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At591

namespace At595

private def port_candidate_vadd_11  : RegionName := "candidate_vadd_11"
private def port_candidate_vsub_12  : RegionName := "candidate_vsub_12"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_11 := port_candidate_vadd_11
  let port_candidate_vsub_12 := port_candidate_vsub_12
  triton {
    r116_z = tl.arange($(n))
    r116_value = (tl.load($(port_candidate_vadd_11) + r116_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r116_value = tl.broadcast_to(r116_value, [$(n)])
    tl.store($(port_candidate_vsub_12) + r116_z, r116_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 595 4 := by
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
    (in0 : 12 ≤ limits (port_candidate_vadd_11)) (out : n ≤ limits (port_candidate_vsub_12)) :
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
    ∃ t, Trace (model M) limits (slice body 595 4) s t := by
  let t := evaluate M 12 s
  exact ⟨t.val, pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At595

namespace At599

private def port_candidate_vsub_12  : RegionName := "candidate_vsub_12"
private def port_candidate_vgt_3  : RegionName := "candidate_vgt_3"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_12 := port_candidate_vsub_12
  let port_candidate_vgt_3 := port_candidate_vgt_3
  triton {
    r117_z = tl.arange($(n))
    r117_value = (tl.cast((r117_z % $(48)), tl.int64) > tl.load($(port_candidate_vsub_12) + ((r117_z / $(48)) % $(12)), dtype=tl.int64))
    r117_value = tl.broadcast_to(r117_value, [$(n)])
    tl.store($(port_candidate_vgt_3) + r117_z, r117_value)
  }

private theorem exact_source  : (code 576).surfaceBody = slice body 599 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 576)
    (in0 : 12 ≤ limits (port_candidate_vsub_12)) (out : n ≤ limits (port_candidate_vgt_3)) :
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
    ∃ t, Trace (model M) limits (slice body 599 4) s t := by
  let t := evaluate M 576 s
  exact ⟨t.val, pin ⟨t.property, safe M 576 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At599

namespace At603

private def port_candidate_vgt_3  : RegionName := "candidate_vgt_3"
private def port_candidate_vmul_26  : RegionName := "candidate_vmul_26"
private def port_candidate_vmasked_fill_3  : RegionName := "candidate_vmasked_fill_3"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_3 := port_candidate_vgt_3
  let port_candidate_vmul_26 := port_candidate_vmul_26
  let port_candidate_vmasked_fill_3 := port_candidate_vmasked_fill_3
  triton {
    r118_z = tl.arange($(n))
    r118_value = tl.where(tl.load($(port_candidate_vgt_3) + ((((r118_z / $(48)) % $(12)) * $(48)) + (r118_z % $(48))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_26) + ((((r118_z / $(576)) % $(8)) * $(576)) + (((r118_z / $(48)) % $(12)) * $(48)) + (r118_z % $(48))), dtype=tl.float32))
    r118_value = r118_value.to(tl.float32)
    r118_value = tl.broadcast_to(r118_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_3) + r118_z, r118_value)
  }

private theorem exact_source  : (code 4608).surfaceBody = slice body 603 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 4608)
    (in0 : 576 ≤ limits (port_candidate_vgt_3)) (in1 : 4608 ≤ limits (port_candidate_vmul_26)) (out : n ≤ limits (port_candidate_vmasked_fill_3)) :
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
    ∃ t, Trace (model M) limits (slice body 603 5) s t := by
  let t := evaluate M 4608 s
  exact ⟨t.val, pin ⟨t.property, safe M 4608 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At603

namespace At608

private def port_candidate_vmasked_fill_3  : RegionName := "candidate_vmasked_fill_3"
private def port_candidate_vsoftmax_3  : RegionName := "candidate_vsoftmax_3"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_3 := port_candidate_vmasked_fill_3
  let port_candidate_vsoftmax_3 := port_candidate_vsoftmax_3
  triton {
    r119_z = tl.arange($(n))
    r119_lane = tl.arange($(48))
    r119_row_values = tl.load($(port_candidate_vmasked_fill_3) + ((((r119_z[:, None] / $(576)) % $(8)) * $(576)) + (((r119_z[:, None] / $(48)) % $(12)) * $(48)) + (r119_lane[None, :] % $(48))), dtype=tl.float32)
    r119_maximum = tl.max(r119_row_values, axis=1, keep_dims=true)
    r119_weights = tl.exp(r119_row_values - r119_maximum)
    r119_total = tl.sum(r119_weights, axis=1)
    r119_maximum = tl.max(r119_row_values, axis=1)
    r119_value = tl.exp(tl.load($(port_candidate_vmasked_fill_3) + ((((r119_z / $(576)) % $(8)) * $(576)) + (((r119_z / $(48)) % $(12)) * $(48)) + (r119_z % $(48))), dtype=tl.float32) - r119_maximum) / r119_total
    r119_value = r119_value.to(tl.float32)
    r119_value = tl.broadcast_to(r119_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_3) + r119_z, r119_value)
  }

private theorem exact_source  : (code 4608).surfaceBody = slice body 608 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 4608)
    (in0 : 4608 ≤ limits (port_candidate_vmasked_fill_3)) (out : n ≤ limits (port_candidate_vsoftmax_3)) :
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
    ∃ t, Trace (model M) limits (slice body 608 11) s t := by
  let t := evaluate M 4608 s
  exact ⟨t.val, pin ⟨t.property, safe M 4608 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At608

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice586
