import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice777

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


namespace At777

private def port_candidate_vbmm_20  : RegionName := "candidate_vbmm_20"
private def port_candidate_vmul_29  : RegionName := "candidate_vmul_29"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_20 := port_candidate_vbmm_20
  let port_candidate_vmul_29 := port_candidate_vmul_29
  triton {
    r152_z = tl.arange($(n))
    r152_value = (tl.load($(port_candidate_vbmm_20) + ((((r152_z / $(288)) % $(8)) * $(288)) + (((r152_z / $(24)) % $(12)) * $(24)) + (r152_z % $(24))), dtype=tl.float32) * 0.07216878364870322)
    r152_value = r152_value.to(tl.float32)
    r152_value = tl.broadcast_to(r152_value, [$(n)])
    tl.store($(port_candidate_vmul_29) + r152_z, r152_value)
  }

private theorem exact_source  : (code 2304).surfaceBody = slice body 777 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2304)
    (in0 : 2304 ≤ limits (port_candidate_vbmm_20)) (out : n ≤ limits (port_candidate_vmul_29)) :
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
    ∃ t, Trace (model M) limits (slice body 777 5) s t := by
  let t := evaluate M 2304 s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At777

namespace At782

private def port_candidate_vadd_14  : RegionName := "candidate_vadd_14"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_14 := port_candidate_vadd_14
  triton {
    r153_z = tl.arange($(n))
    r153_value = (tl.cast(r153_z, tl.int64) + tl.full([], $(24), dtype=tl.int64))
    r153_value = tl.broadcast_to(r153_value, [$(n)])
    tl.store($(port_candidate_vadd_14) + r153_z, r153_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 782 4 := by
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
     (out : n ≤ limits (port_candidate_vadd_14)) :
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
    ∃ t, Trace (model M) limits (slice body 782 4) s t := by
  let t := evaluate M 12 s
  exact ⟨t.val, pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At782

namespace At786

private def port_candidate_vadd_14  : RegionName := "candidate_vadd_14"
private def port_candidate_vsub_15  : RegionName := "candidate_vsub_15"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_14 := port_candidate_vadd_14
  let port_candidate_vsub_15 := port_candidate_vsub_15
  triton {
    r154_z = tl.arange($(n))
    r154_value = (tl.load($(port_candidate_vadd_14) + r154_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r154_value = tl.broadcast_to(r154_value, [$(n)])
    tl.store($(port_candidate_vsub_15) + r154_z, r154_value)
  }

private theorem exact_source  : (code 12).surfaceBody = slice body 786 4 := by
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
    (in0 : 12 ≤ limits (port_candidate_vadd_14)) (out : n ≤ limits (port_candidate_vsub_15)) :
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
    ∃ t, Trace (model M) limits (slice body 786 4) s t := by
  let t := evaluate M 12 s
  exact ⟨t.val, pin ⟨t.property, safe M 12 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At786

namespace At790

private def port_candidate_vsub_15  : RegionName := "candidate_vsub_15"
private def port_candidate_vgt_6  : RegionName := "candidate_vgt_6"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_15 := port_candidate_vsub_15
  let port_candidate_vgt_6 := port_candidate_vgt_6
  triton {
    r155_z = tl.arange($(n))
    r155_value = (tl.cast((r155_z % $(24)), tl.int64) > tl.load($(port_candidate_vsub_15) + ((r155_z / $(24)) % $(12)), dtype=tl.int64))
    r155_value = tl.broadcast_to(r155_value, [$(n)])
    tl.store($(port_candidate_vgt_6) + r155_z, r155_value)
  }

private theorem exact_source  : (code 288).surfaceBody = slice body 790 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 288)
    (in0 : 12 ≤ limits (port_candidate_vsub_15)) (out : n ≤ limits (port_candidate_vgt_6)) :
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
    ∃ t, Trace (model M) limits (slice body 790 4) s t := by
  let t := evaluate M 288 s
  exact ⟨t.val, pin ⟨t.property, safe M 288 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At790

namespace At794

private def port_candidate_vgt_6  : RegionName := "candidate_vgt_6"
private def port_candidate_vmul_29  : RegionName := "candidate_vmul_29"
private def port_candidate_vmasked_fill_6  : RegionName := "candidate_vmasked_fill_6"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_6 := port_candidate_vgt_6
  let port_candidate_vmul_29 := port_candidate_vmul_29
  let port_candidate_vmasked_fill_6 := port_candidate_vmasked_fill_6
  triton {
    r156_z = tl.arange($(n))
    r156_value = tl.where(tl.load($(port_candidate_vgt_6) + ((((r156_z / $(24)) % $(12)) * $(24)) + (r156_z % $(24))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_29) + ((((r156_z / $(288)) % $(8)) * $(288)) + (((r156_z / $(24)) % $(12)) * $(24)) + (r156_z % $(24))), dtype=tl.float32))
    r156_value = r156_value.to(tl.float32)
    r156_value = tl.broadcast_to(r156_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_6) + r156_z, r156_value)
  }

private theorem exact_source  : (code 2304).surfaceBody = slice body 794 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2304)
    (in0 : 288 ≤ limits (port_candidate_vgt_6)) (in1 : 2304 ≤ limits (port_candidate_vmul_29)) (out : n ≤ limits (port_candidate_vmasked_fill_6)) :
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
    ∃ t, Trace (model M) limits (slice body 794 5) s t := by
  let t := evaluate M 2304 s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At794

namespace At799

private def port_candidate_vmasked_fill_6  : RegionName := "candidate_vmasked_fill_6"
private def port_candidate_vsoftmax_6  : RegionName := "candidate_vsoftmax_6"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_6 := port_candidate_vmasked_fill_6
  let port_candidate_vsoftmax_6 := port_candidate_vsoftmax_6
  triton {
    r157_z = tl.arange($(n))
    r157_lane = tl.arange($(24))
    r157_row_values = tl.load($(port_candidate_vmasked_fill_6) + ((((r157_z[:, None] / $(288)) % $(8)) * $(288)) + (((r157_z[:, None] / $(24)) % $(12)) * $(24)) + (r157_lane[None, :] % $(24))), dtype=tl.float32)
    r157_maximum = tl.max(r157_row_values, axis=1, keep_dims=true)
    r157_weights = tl.exp(r157_row_values - r157_maximum)
    r157_total = tl.sum(r157_weights, axis=1)
    r157_maximum = tl.max(r157_row_values, axis=1)
    r157_value = tl.exp(tl.load($(port_candidate_vmasked_fill_6) + ((((r157_z / $(288)) % $(8)) * $(288)) + (((r157_z / $(24)) % $(12)) * $(24)) + (r157_z % $(24))), dtype=tl.float32) - r157_maximum) / r157_total
    r157_value = r157_value.to(tl.float32)
    r157_value = tl.broadcast_to(r157_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_6) + r157_z, r157_value)
  }

private theorem exact_source  : (code 2304).surfaceBody = slice body 799 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2304)
    (in0 : 2304 ≤ limits (port_candidate_vmasked_fill_6)) (out : n ≤ limits (port_candidate_vsoftmax_6)) :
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
    ∃ t, Trace (model M) limits (slice body 799 11) s t := by
  let t := evaluate M 2304 s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At799

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice777
