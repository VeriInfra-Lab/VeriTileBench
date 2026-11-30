import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice698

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


namespace At698

private def port_candidate_vbmm_16  : RegionName := "candidate_vbmm_16"
private def port_candidate_vmul_28  : RegionName := "candidate_vmul_28"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_16 := port_candidate_vbmm_16
  let port_candidate_vmul_28 := port_candidate_vmul_28
  triton {
    r136_z = tl.arange($(n))
    r136_value = (tl.load($(port_candidate_vbmm_16) + ((((r136_z / $(1024)) % $(8)) * $(1024)) + (((r136_z / $(64)) % $(16)) * $(64)) + (r136_z % $(64))), dtype=tl.float32) * 0.07216878364870322)
    r136_value = r136_value.to(tl.float32)
    r136_value = tl.broadcast_to(r136_value, [$(n)])
    tl.store($(port_candidate_vmul_28) + r136_z, r136_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 698 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 8192)
    (in0 : 8192 ≤ limits (port_candidate_vbmm_16)) (out : n ≤ limits (port_candidate_vmul_28)) :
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
    ∃ t, Trace (model M) limits (slice body 698 5) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At698

namespace At703

private def port_candidate_vadd_13  : RegionName := "candidate_vadd_13"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_13 := port_candidate_vadd_13
  triton {
    r137_z = tl.arange($(n))
    r137_value = (tl.cast(r137_z, tl.int64) + tl.full([], $(64), dtype=tl.int64))
    r137_value = tl.broadcast_to(r137_value, [$(n)])
    tl.store($(port_candidate_vadd_13) + r137_z, r137_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 703 4 := by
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
     (out : n ≤ limits (port_candidate_vadd_13)) :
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
    ∃ t, Trace (model M) limits (slice body 703 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At703

namespace At707

private def port_candidate_vadd_13  : RegionName := "candidate_vadd_13"
private def port_candidate_vsub_14  : RegionName := "candidate_vsub_14"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_13 := port_candidate_vadd_13
  let port_candidate_vsub_14 := port_candidate_vsub_14
  triton {
    r138_z = tl.arange($(n))
    r138_value = (tl.load($(port_candidate_vadd_13) + r138_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r138_value = tl.broadcast_to(r138_value, [$(n)])
    tl.store($(port_candidate_vsub_14) + r138_z, r138_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 707 4 := by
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
    (in0 : 16 ≤ limits (port_candidate_vadd_13)) (out : n ≤ limits (port_candidate_vsub_14)) :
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
    ∃ t, Trace (model M) limits (slice body 707 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At707

namespace At711

private def port_candidate_vsub_14  : RegionName := "candidate_vsub_14"
private def port_candidate_vgt_5  : RegionName := "candidate_vgt_5"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_14 := port_candidate_vsub_14
  let port_candidate_vgt_5 := port_candidate_vgt_5
  triton {
    r139_z = tl.arange($(n))
    r139_value = (tl.cast((r139_z % $(64)), tl.int64) > tl.load($(port_candidate_vsub_14) + ((r139_z / $(64)) % $(16)), dtype=tl.int64))
    r139_value = tl.broadcast_to(r139_value, [$(n)])
    tl.store($(port_candidate_vgt_5) + r139_z, r139_value)
  }

private theorem exact_source  : (code 1024).surfaceBody = slice body 711 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 1024)
    (in0 : 16 ≤ limits (port_candidate_vsub_14)) (out : n ≤ limits (port_candidate_vgt_5)) :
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
    ∃ t, Trace (model M) limits (slice body 711 4) s t := by
  let t := evaluate M 1024 s
  exact ⟨t.val, pin ⟨t.property, safe M 1024 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At711

namespace At715

private def port_candidate_vgt_5  : RegionName := "candidate_vgt_5"
private def port_candidate_vmul_28  : RegionName := "candidate_vmul_28"
private def port_candidate_vmasked_fill_5  : RegionName := "candidate_vmasked_fill_5"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_5 := port_candidate_vgt_5
  let port_candidate_vmul_28 := port_candidate_vmul_28
  let port_candidate_vmasked_fill_5 := port_candidate_vmasked_fill_5
  triton {
    r140_z = tl.arange($(n))
    r140_value = tl.where(tl.load($(port_candidate_vgt_5) + ((((r140_z / $(64)) % $(16)) * $(64)) + (r140_z % $(64))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_28) + ((((r140_z / $(1024)) % $(8)) * $(1024)) + (((r140_z / $(64)) % $(16)) * $(64)) + (r140_z % $(64))), dtype=tl.float32))
    r140_value = r140_value.to(tl.float32)
    r140_value = tl.broadcast_to(r140_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_5) + r140_z, r140_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 715 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 8192)
    (in0 : 1024 ≤ limits (port_candidate_vgt_5)) (in1 : 8192 ≤ limits (port_candidate_vmul_28)) (out : n ≤ limits (port_candidate_vmasked_fill_5)) :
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
    ∃ t, Trace (model M) limits (slice body 715 5) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At715

namespace At720

private def port_candidate_vmasked_fill_5  : RegionName := "candidate_vmasked_fill_5"
private def port_candidate_vsoftmax_5  : RegionName := "candidate_vsoftmax_5"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_5 := port_candidate_vmasked_fill_5
  let port_candidate_vsoftmax_5 := port_candidate_vsoftmax_5
  triton {
    r141_z = tl.arange($(n))
    r141_lane = tl.arange($(64))
    r141_row_values = tl.load($(port_candidate_vmasked_fill_5) + ((((r141_z[:, None] / $(1024)) % $(8)) * $(1024)) + (((r141_z[:, None] / $(64)) % $(16)) * $(64)) + (r141_lane[None, :] % $(64))), dtype=tl.float32)
    r141_maximum = tl.max(r141_row_values, axis=1, keep_dims=true)
    r141_weights = tl.exp(r141_row_values - r141_maximum)
    r141_total = tl.sum(r141_weights, axis=1)
    r141_maximum = tl.max(r141_row_values, axis=1)
    r141_value = tl.exp(tl.load($(port_candidate_vmasked_fill_5) + ((((r141_z / $(1024)) % $(8)) * $(1024)) + (((r141_z / $(64)) % $(16)) * $(64)) + (r141_z % $(64))), dtype=tl.float32) - r141_maximum) / r141_total
    r141_value = r141_value.to(tl.float32)
    r141_value = tl.broadcast_to(r141_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_5) + r141_z, r141_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 720 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 8192)
    (in0 : 8192 ≤ limits (port_candidate_vmasked_fill_5)) (out : n ≤ limits (port_candidate_vsoftmax_5)) :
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
    ∃ t, Trace (model M) limits (slice body 720 11) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At720

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice698
