import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice841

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


namespace At841

private def port_candidate_vadd_19 (reuse : Bool) : RegionName := "candidate_vadd_19"
private def port_candidate_vsub_14 (reuse : Bool) : RegionName := "candidate_vsub_14"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_19 := port_candidate_vadd_19 reuse
  let port_candidate_vsub_14 := port_candidate_vsub_14 reuse
  triton {
    r157_z = tl.arange($(n))
    r157_value = (tl.load($(port_candidate_vadd_19) + r157_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r157_value = tl.broadcast_to(r157_value, [$(n)])
    tl.store($(port_candidate_vsub_14) + r157_z, r157_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 841 4 := by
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
    (in0 : 16 ≤ limits reuse (port_candidate_vadd_19 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_14 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 841 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At841

namespace At845

private def port_candidate_vsub_14 (reuse : Bool) : RegionName := "candidate_vsub_14"
private def port_candidate_vgt_5 (reuse : Bool) : RegionName := "candidate_vgt_5"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_14 := port_candidate_vsub_14 reuse
  let port_candidate_vgt_5 := port_candidate_vgt_5 reuse
  triton {
    r158_z = tl.arange($(n))
    r158_value = (tl.cast((r158_z % $(64)), tl.int64) > tl.load($(port_candidate_vsub_14) + ((r158_z / $(64)) % $(16)), dtype=tl.int64))
    r158_value = tl.broadcast_to(r158_value, [$(n)])
    tl.store($(port_candidate_vgt_5) + r158_z, r158_value)
  }

private theorem exact_source (reuse : Bool) : (code 1024 reuse).surfaceBody = slice (body reuse) 845 4 := by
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
    (in0 : 16 ≤ limits reuse (port_candidate_vsub_14 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_5 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 845 4) s t := by
  let t := evaluate M 1024 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 1024 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At845

namespace At849

private def port_candidate_vgt_5 (reuse : Bool) : RegionName := "candidate_vgt_5"
private def port_candidate_vmul_28 (reuse : Bool) : RegionName := "candidate_vmul_28"
private def port_candidate_vmasked_fill_5 (reuse : Bool) : RegionName := "candidate_vmasked_fill_5"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_5 := port_candidate_vgt_5 reuse
  let port_candidate_vmul_28 := port_candidate_vmul_28 reuse
  let port_candidate_vmasked_fill_5 := port_candidate_vmasked_fill_5 reuse
  triton {
    r159_z = tl.arange($(n))
    r159_value = tl.where(tl.load($(port_candidate_vgt_5) + ((((r159_z / $(64)) % $(16)) * $(64)) + (r159_z % $(64))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_28) + ((((r159_z / $(1024)) % $(8)) * $(1024)) + (((r159_z / $(64)) % $(16)) * $(64)) + (r159_z % $(64))), dtype=tl.float32))
    r159_value = r159_value.to(tl.float32)
    r159_value = tl.broadcast_to(r159_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_5) + r159_z, r159_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 849 5 := by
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
    (in0 : 1024 ≤ limits reuse (port_candidate_vgt_5 reuse)) (in1 : 8192 ≤ limits reuse (port_candidate_vmul_28 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_5 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 849 5) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At849

namespace At854

private def port_candidate_vmasked_fill_5 (reuse : Bool) : RegionName := "candidate_vmasked_fill_5"
private def port_candidate_vsoftmax_5 (reuse : Bool) : RegionName := "candidate_vsoftmax_5"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_5 := port_candidate_vmasked_fill_5 reuse
  let port_candidate_vsoftmax_5 := port_candidate_vsoftmax_5 reuse
  triton {
    r160_z = tl.arange($(n))
    r160_lane = tl.arange($(64))
    r160_row_values = tl.load($(port_candidate_vmasked_fill_5) + ((((r160_z[:, None] / $(1024)) % $(8)) * $(1024)) + (((r160_z[:, None] / $(64)) % $(16)) * $(64)) + (r160_lane[None, :] % $(64))), dtype=tl.float32)
    r160_maximum = tl.max(r160_row_values, axis=1, keep_dims=true)
    r160_weights = tl.exp(r160_row_values - r160_maximum)
    r160_total = tl.sum(r160_weights, axis=1)
    r160_maximum = tl.max(r160_row_values, axis=1)
    r160_value = tl.exp(tl.load($(port_candidate_vmasked_fill_5) + ((((r160_z / $(1024)) % $(8)) * $(1024)) + (((r160_z / $(64)) % $(16)) * $(64)) + (r160_z % $(64))), dtype=tl.float32) - r160_maximum) / r160_total
    r160_value = r160_value.to(tl.float32)
    r160_value = tl.broadcast_to(r160_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_5) + r160_z, r160_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 854 11 := by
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
    (in0 : 8192 ≤ limits reuse (port_candidate_vmasked_fill_5 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_5 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 854 11) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At854

namespace At865

private def port_candidate_vsoftmax_5 (reuse : Bool) : RegionName := "candidate_vsoftmax_5"
private def port_candidate_vto_copy_58 (reuse : Bool) : RegionName := "candidate_vto_copy_58"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_5 := port_candidate_vsoftmax_5 reuse
  let port_candidate_vto_copy_58 := port_candidate_vto_copy_58 reuse
  triton {
    r161_z = tl.arange($(n))
    r161_value = tl.load($(port_candidate_vsoftmax_5) + ((((r161_z / $(1024)) % $(8)) * $(1024)) + (((r161_z / $(64)) % $(16)) * $(64)) + (r161_z % $(64))), dtype=tl.float32)
    r161_value = r161_value.to(tl.bfloat16)
    r161_value = tl.broadcast_to(r161_value, [$(n)])
    tl.store($(port_candidate_vto_copy_58) + r161_z, r161_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 865 5 := by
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
    (in0 : 8192 ≤ limits reuse (port_candidate_vsoftmax_5 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_58 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 865 5) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At865

namespace At878

private def port_candidate_vmm_10 (reuse : Bool) : RegionName := "candidate_vmm_10"
private def port_candidate_vmm_12 (reuse : Bool) : RegionName := "candidate_vmm_12"
private def port_candidate_vmm_14 (reuse : Bool) : RegionName := "candidate_vmm_14"
private def port_candidate_vcat_7 (reuse : Bool) : RegionName := if reuse then "candidate_vcat_8" else "candidate_vcat_7"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_10 := port_candidate_vmm_10 reuse
  let port_candidate_vmm_12 := port_candidate_vmm_12 reuse
  let port_candidate_vmm_14 := port_candidate_vmm_14 reuse
  let port_candidate_vcat_7 := port_candidate_vcat_7 reuse
  triton {
    r163_z = tl.arange($(n))
    r163_value = tl.where(((r163_z / $(4096)) % $(32)) < $(12), tl.load($(port_candidate_vmm_10) + (((((((r163_z / $(512)) % $(8)) * $(12)) + (((r163_z / $(4096)) % $(32)) - $(0))) % $(96)) * $(512)) + (r163_z % $(512))), dtype=tl.bfloat16), tl.where(((r163_z / $(4096)) % $(32)) < $(16), tl.load($(port_candidate_vmm_12) + (((((((r163_z / $(512)) % $(8)) * $(4)) + (((r163_z / $(4096)) % $(32)) - $(12))) % $(32)) * $(512)) + (r163_z % $(512))), dtype=tl.bfloat16), tl.load($(port_candidate_vmm_14) + (((((((r163_z / $(512)) % $(8)) * $(16)) + (((r163_z / $(4096)) % $(32)) - $(16))) % $(128)) * $(512)) + (r163_z % $(512))), dtype=tl.bfloat16)))
    r163_value = r163_value.to(tl.bfloat16)
    r163_value = tl.broadcast_to(r163_value, [$(n)])
    tl.store($(port_candidate_vcat_7) + r163_z, r163_value)
  }

private theorem exact_source (reuse : Bool) : (code 131072 reuse).surfaceBody = slice (body reuse) 878 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 131072)
    (in0 : 49152 ≤ limits reuse (port_candidate_vmm_10 reuse)) (in1 : 16384 ≤ limits reuse (port_candidate_vmm_12 reuse)) (in2 : 65536 ≤ limits reuse (port_candidate_vmm_14 reuse)) (out : n ≤ limits reuse (port_candidate_vcat_7 reuse)) :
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
    | refine Nat.lt_of_lt_of_le ?_ in2
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 878 5) s t := by
  let t := evaluate M 131072 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 131072 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At878

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice841
