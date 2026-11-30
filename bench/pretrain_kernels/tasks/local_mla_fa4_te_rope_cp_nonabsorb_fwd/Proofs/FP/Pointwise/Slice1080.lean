import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice1080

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


namespace At1080

private def port_candidate_vbmm_32  : RegionName := "candidate_vbmm_32"
private def port_candidate_vmul_34  : RegionName := "candidate_vmul_34"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_32 := port_candidate_vbmm_32
  let port_candidate_vmul_34 := port_candidate_vmul_34
  triton {
    r212_z = tl.arange($(n))
    r212_value = (tl.load($(port_candidate_vbmm_32) + ((((r212_z / $(768)) % $(8)) * $(768)) + (((r212_z / $(48)) % $(16)) * $(48)) + (r212_z % $(48))), dtype=tl.float32) * 0.07216878364870322)
    r212_value = r212_value.to(tl.float32)
    r212_value = tl.broadcast_to(r212_value, [$(n)])
    tl.store($(port_candidate_vmul_34) + r212_z, r212_value)
  }

private theorem exact_source  : (code 6144).surfaceBody = slice body 1080 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 6144)
    (in0 : 6144 ≤ limits (port_candidate_vbmm_32)) (out : n ≤ limits (port_candidate_vmul_34)) :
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
    ∃ t, Trace (model M) limits (slice body 1080 5) s t := by
  let t := evaluate M 6144 s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1080

namespace At1085

private def port_candidate_vadd_19  : RegionName := "candidate_vadd_19"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_19 := port_candidate_vadd_19
  triton {
    r213_z = tl.arange($(n))
    r213_value = (tl.cast(r213_z, tl.int64) + tl.full([], $(48), dtype=tl.int64))
    r213_value = tl.broadcast_to(r213_value, [$(n)])
    tl.store($(port_candidate_vadd_19) + r213_z, r213_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 1085 4 := by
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
     (out : n ≤ limits (port_candidate_vadd_19)) :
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
    ∃ t, Trace (model M) limits (slice body 1085 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1085

namespace At1089

private def port_candidate_vadd_19  : RegionName := "candidate_vadd_19"
private def port_candidate_vsub_20  : RegionName := "candidate_vsub_20"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_19 := port_candidate_vadd_19
  let port_candidate_vsub_20 := port_candidate_vsub_20
  triton {
    r214_z = tl.arange($(n))
    r214_value = (tl.load($(port_candidate_vadd_19) + r214_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r214_value = tl.broadcast_to(r214_value, [$(n)])
    tl.store($(port_candidate_vsub_20) + r214_z, r214_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 1089 4 := by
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
    (in0 : 16 ≤ limits (port_candidate_vadd_19)) (out : n ≤ limits (port_candidate_vsub_20)) :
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
    ∃ t, Trace (model M) limits (slice body 1089 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1089

namespace At1093

private def port_candidate_vsub_20  : RegionName := "candidate_vsub_20"
private def port_candidate_vgt_11  : RegionName := "candidate_vgt_11"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_20 := port_candidate_vsub_20
  let port_candidate_vgt_11 := port_candidate_vgt_11
  triton {
    r215_z = tl.arange($(n))
    r215_value = (tl.cast((r215_z % $(48)), tl.int64) > tl.load($(port_candidate_vsub_20) + ((r215_z / $(48)) % $(16)), dtype=tl.int64))
    r215_value = tl.broadcast_to(r215_value, [$(n)])
    tl.store($(port_candidate_vgt_11) + r215_z, r215_value)
  }

private theorem exact_source  : (code 768).surfaceBody = slice body 1093 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 768)
    (in0 : 16 ≤ limits (port_candidate_vsub_20)) (out : n ≤ limits (port_candidate_vgt_11)) :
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
    ∃ t, Trace (model M) limits (slice body 1093 4) s t := by
  let t := evaluate M 768 s
  exact ⟨t.val, pin ⟨t.property, safe M 768 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1093

namespace At1097

private def port_candidate_vgt_11  : RegionName := "candidate_vgt_11"
private def port_candidate_vmul_34  : RegionName := "candidate_vmul_34"
private def port_candidate_vmasked_fill_11  : RegionName := "candidate_vmasked_fill_11"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_11 := port_candidate_vgt_11
  let port_candidate_vmul_34 := port_candidate_vmul_34
  let port_candidate_vmasked_fill_11 := port_candidate_vmasked_fill_11
  triton {
    r216_z = tl.arange($(n))
    r216_value = tl.where(tl.load($(port_candidate_vgt_11) + ((((r216_z / $(48)) % $(16)) * $(48)) + (r216_z % $(48))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_34) + ((((r216_z / $(768)) % $(8)) * $(768)) + (((r216_z / $(48)) % $(16)) * $(48)) + (r216_z % $(48))), dtype=tl.float32))
    r216_value = r216_value.to(tl.float32)
    r216_value = tl.broadcast_to(r216_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_11) + r216_z, r216_value)
  }

private theorem exact_source  : (code 6144).surfaceBody = slice body 1097 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 6144)
    (in0 : 768 ≤ limits (port_candidate_vgt_11)) (in1 : 6144 ≤ limits (port_candidate_vmul_34)) (out : n ≤ limits (port_candidate_vmasked_fill_11)) :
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
    ∃ t, Trace (model M) limits (slice body 1097 5) s t := by
  let t := evaluate M 6144 s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1097

namespace At1102

private def port_candidate_vmasked_fill_11  : RegionName := "candidate_vmasked_fill_11"
private def port_candidate_vsoftmax_11  : RegionName := "candidate_vsoftmax_11"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_11 := port_candidate_vmasked_fill_11
  let port_candidate_vsoftmax_11 := port_candidate_vsoftmax_11
  triton {
    r217_z = tl.arange($(n))
    r217_lane = tl.arange($(48))
    r217_row_values = tl.load($(port_candidate_vmasked_fill_11) + ((((r217_z[:, None] / $(768)) % $(8)) * $(768)) + (((r217_z[:, None] / $(48)) % $(16)) * $(48)) + (r217_lane[None, :] % $(48))), dtype=tl.float32)
    r217_maximum = tl.max(r217_row_values, axis=1, keep_dims=true)
    r217_weights = tl.exp(r217_row_values - r217_maximum)
    r217_total = tl.sum(r217_weights, axis=1)
    r217_maximum = tl.max(r217_row_values, axis=1)
    r217_value = tl.exp(tl.load($(port_candidate_vmasked_fill_11) + ((((r217_z / $(768)) % $(8)) * $(768)) + (((r217_z / $(48)) % $(16)) * $(48)) + (r217_z % $(48))), dtype=tl.float32) - r217_maximum) / r217_total
    r217_value = r217_value.to(tl.float32)
    r217_value = tl.broadcast_to(r217_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_11) + r217_z, r217_value)
  }

private theorem exact_source  : (code 6144).surfaceBody = slice body 1102 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 6144)
    (in0 : 6144 ≤ limits (port_candidate_vmasked_fill_11)) (out : n ≤ limits (port_candidate_vsoftmax_11)) :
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
    ∃ t, Trace (model M) limits (slice body 1102 11) s t := by
  let t := evaluate M 6144 s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1102

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice1080
