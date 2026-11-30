import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice395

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


namespace At395

private def port_candidate_vbmm_4  : RegionName := "candidate_vbmm_4"
private def port_candidate_vmul_23  : RegionName := "candidate_vmul_23"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_4 := port_candidate_vbmm_4
  let port_candidate_vmul_23 := port_candidate_vmul_23
  triton {
    r76_z = tl.arange($(n))
    r76_value = (tl.load($(port_candidate_vbmm_4) + ((((r76_z / $(144)) % $(8)) * $(144)) + (((r76_z / $(12)) % $(12)) * $(12)) + (r76_z % $(12))), dtype=tl.float32) * 0.07216878364870322)
    r76_value = r76_value.to(tl.float32)
    r76_value = tl.broadcast_to(r76_value, [$(n)])
    tl.store($(port_candidate_vmul_23) + r76_z, r76_value)
  }

private theorem exact_source  : (code 1152).surfaceBody = slice body 395 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 1152)
    (in0 : 1152 ≤ limits (port_candidate_vbmm_4)) (out : n ≤ limits (port_candidate_vmul_23)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 395 5) s (evaluate M 1152 s).val := by
  let t := evaluate M 1152 s
  exact pin ⟨t.property, safe M 1152 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 395 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At395

namespace At400

private def port_candidate_vadd_8  : RegionName := "candidate_vadd_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_8 := port_candidate_vadd_8
  triton {
    r77_z = tl.arange($(n))
    r77_value = (tl.cast(r77_z, tl.int64) + tl.full([], $(12), dtype=tl.int64))
    r77_value = tl.broadcast_to(r77_value, [$(n)])
    tl.store($(port_candidate_vadd_8) + r77_z, r77_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 400 4 := by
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
     (out : n ≤ limits (port_candidate_vadd_8)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 400 4) s (evaluate M 12 s).val := by
  let t := evaluate M 12 s
  exact pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 400 4) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At400

namespace At404

private def port_candidate_vadd_8  : RegionName := "candidate_vadd_8"
private def port_candidate_vsub_9  : RegionName := "candidate_vsub_9"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_8 := port_candidate_vadd_8
  let port_candidate_vsub_9 := port_candidate_vsub_9
  triton {
    r78_z = tl.arange($(n))
    r78_value = (tl.load($(port_candidate_vadd_8) + r78_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r78_value = tl.broadcast_to(r78_value, [$(n)])
    tl.store($(port_candidate_vsub_9) + r78_z, r78_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 404 4 := by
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
    (in0 : 12 ≤ limits (port_candidate_vadd_8)) (out : n ≤ limits (port_candidate_vsub_9)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 404 4) s (evaluate M 12 s).val := by
  let t := evaluate M 12 s
  exact pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 404 4) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At404

namespace At408

private def port_candidate_vsub_9  : RegionName := "candidate_vsub_9"
private def port_candidate_vgt  : RegionName := "candidate_vgt"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_9 := port_candidate_vsub_9
  let port_candidate_vgt := port_candidate_vgt
  triton {
    r79_z = tl.arange($(n))
    r79_value = (tl.cast((r79_z % $(12)), tl.int64) > tl.load($(port_candidate_vsub_9) + ((r79_z / $(12)) % $(12)), dtype=tl.int64))
    r79_value = tl.broadcast_to(r79_value, [$(n)])
    tl.store($(port_candidate_vgt) + r79_z, r79_value)
  }

private theorem exact_source  : (code 144).surfaceBody = slice body 408 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 144)
    (in0 : 12 ≤ limits (port_candidate_vsub_9)) (out : n ≤ limits (port_candidate_vgt)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 408 4) s (evaluate M 144 s).val := by
  let t := evaluate M 144 s
  exact pin ⟨t.property, safe M 144 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 408 4) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At408

namespace At412

private def port_candidate_vgt  : RegionName := "candidate_vgt"
private def port_candidate_vmul_23  : RegionName := "candidate_vmul_23"
private def port_candidate_vmasked_fill  : RegionName := "candidate_vmasked_fill"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt := port_candidate_vgt
  let port_candidate_vmul_23 := port_candidate_vmul_23
  let port_candidate_vmasked_fill := port_candidate_vmasked_fill
  triton {
    r80_z = tl.arange($(n))
    r80_value = tl.where(tl.load($(port_candidate_vgt) + ((((r80_z / $(12)) % $(12)) * $(12)) + (r80_z % $(12))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_23) + ((((r80_z / $(144)) % $(8)) * $(144)) + (((r80_z / $(12)) % $(12)) * $(12)) + (r80_z % $(12))), dtype=tl.float32))
    r80_value = r80_value.to(tl.float32)
    r80_value = tl.broadcast_to(r80_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill) + r80_z, r80_value)
  }

private theorem exact_source  : (code 1152).surfaceBody = slice body 412 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 1152)
    (in0 : 144 ≤ limits (port_candidate_vgt)) (in1 : 1152 ≤ limits (port_candidate_vmul_23)) (out : n ≤ limits (port_candidate_vmasked_fill)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 412 5) s (evaluate M 1152 s).val := by
  let t := evaluate M 1152 s
  exact pin ⟨t.property, safe M 1152 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 412 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At412

namespace At417

private def port_candidate_vmasked_fill  : RegionName := "candidate_vmasked_fill"
private def port_candidate_vsoftmax  : RegionName := "candidate_vsoftmax"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill := port_candidate_vmasked_fill
  let port_candidate_vsoftmax := port_candidate_vsoftmax
  triton {
    r81_z = tl.arange($(n))
    r81_lane = tl.arange($(12))
    r81_row_values = tl.load($(port_candidate_vmasked_fill) + ((((r81_z[:, None] / $(144)) % $(8)) * $(144)) + (((r81_z[:, None] / $(12)) % $(12)) * $(12)) + (r81_lane[None, :] % $(12))), dtype=tl.float32)
    r81_maximum = tl.max(r81_row_values, axis=1, keep_dims=true)
    r81_weights = tl.exp(r81_row_values - r81_maximum)
    r81_total = tl.sum(r81_weights, axis=1)
    r81_maximum = tl.max(r81_row_values, axis=1)
    r81_value = tl.exp(tl.load($(port_candidate_vmasked_fill) + ((((r81_z / $(144)) % $(8)) * $(144)) + (((r81_z / $(12)) % $(12)) * $(12)) + (r81_z % $(12))), dtype=tl.float32) - r81_maximum) / r81_total
    r81_value = r81_value.to(tl.float32)
    r81_value = tl.broadcast_to(r81_value, [$(n)])
    tl.store($(port_candidate_vsoftmax) + r81_z, r81_value)
  }

private theorem exact_source  : (code 1152).surfaceBody = slice body 417 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 1152)
    (in0 : 1152 ≤ limits (port_candidate_vmasked_fill)) (out : n ≤ limits (port_candidate_vsoftmax)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 417 11) s (evaluate M 1152 s).val := by
  let t := evaluate M 1152 s
  exact pin ⟨t.property, safe M 1152 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 417 11) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At417

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice395
