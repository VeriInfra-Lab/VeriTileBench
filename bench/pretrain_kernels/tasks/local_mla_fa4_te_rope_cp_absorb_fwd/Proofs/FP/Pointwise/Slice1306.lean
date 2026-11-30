import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1306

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


namespace At1306

private def port_candidate_vsoftmax_10 (reuse : Bool) : RegionName := "candidate_vsoftmax_10"
private def port_candidate_vto_copy_83 (reuse : Bool) : RegionName := "candidate_vto_copy_83"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_10 := port_candidate_vsoftmax_10 reuse
  let port_candidate_vto_copy_83 := port_candidate_vto_copy_83 reuse
  triton {
    r242_z = tl.arange($(n))
    r242_value = tl.load($(port_candidate_vsoftmax_10) + ((((r242_z / $(48)) % $(8)) * $(48)) + (((r242_z / $(12)) % $(4)) * $(12)) + (r242_z % $(12))), dtype=tl.float32)
    r242_value = r242_value.to(tl.bfloat16)
    r242_value = tl.broadcast_to(r242_value, [$(n)])
    tl.store($(port_candidate_vto_copy_83) + r242_z, r242_value)
  }

private theorem exact_source (reuse : Bool) : (code 384 reuse).surfaceBody = slice (body reuse) 1306 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 384)
    (in0 : 384 ≤ limits reuse (port_candidate_vsoftmax_10 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_83 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1306 5) s t := by
  let t := evaluate M 384 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 384 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1306

namespace At1319

private def port_candidate_vadd_6 (reuse : Bool) : RegionName := "candidate_vadd_6"
private def port_candidate_vto_copy_84 (reuse : Bool) : RegionName := "candidate_vto_copy_84"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_6 := port_candidate_vadd_6 reuse
  let port_candidate_vto_copy_84 := port_candidate_vto_copy_84 reuse
  triton {
    r244_z = tl.arange($(n))
    r244_value = tl.load($(port_candidate_vadd_6) + ((((r244_z / $(64)) % $(16)) * $(512)) + (((r244_z / $(1024)) % $(8)) * $(64)) + (r244_z % $(64)) + $(57344)), dtype=tl.bfloat16)
    r244_value = r244_value.to(tl.float32)
    r244_value = tl.broadcast_to(r244_value, [$(n)])
    tl.store($(port_candidate_vto_copy_84) + r244_z, r244_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 1319 5 := by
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
    (in0 : 65536 ≤ limits reuse (port_candidate_vadd_6 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_84 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1319 5) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1319

namespace At1324

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_85 (reuse : Bool) : RegionName := "candidate_vto_copy_85"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_85 := port_candidate_vto_copy_85 reuse
  triton {
    r245_z = tl.arange($(n))
    r245_value = tl.load($(port_candidate_vindex_2) + ((((r245_z / $(64)) % $(48)) * $(576)) + (r245_z % $(64)) + $(37376)), dtype=tl.bfloat16)
    r245_value = r245_value.to(tl.float32)
    r245_value = tl.broadcast_to(r245_value, [$(n)])
    tl.store($(port_candidate_vto_copy_85) + r245_z, r245_value)
  }

private theorem exact_source (reuse : Bool) : (code 3072 reuse).surfaceBody = slice (body reuse) 1324 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 3072)
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_85 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1324 5) s t := by
  let t := evaluate M 3072 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 3072 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1324

namespace At1333

private def port_candidate_vbmm_17 (reuse : Bool) : RegionName := "candidate_vbmm_17"
private def port_candidate_vto_copy_86 (reuse : Bool) : RegionName := "candidate_vto_copy_86"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_17 := port_candidate_vbmm_17 reuse
  let port_candidate_vto_copy_86 := port_candidate_vto_copy_86 reuse
  triton {
    r247_z = tl.arange($(n))
    r247_value = tl.load($(port_candidate_vbmm_17) + ((((r247_z / $(8192)) % $(8)) * $(16384)) + (((r247_z / $(512)) % $(16)) * $(512)) + (r247_z % $(512)) + $(8192)), dtype=tl.bfloat16)
    r247_value = r247_value.to(tl.float32)
    r247_value = tl.broadcast_to(r247_value, [$(n)])
    tl.store($(port_candidate_vto_copy_86) + r247_z, r247_value)
  }

private theorem exact_source (reuse : Bool) : (code 65536 reuse).surfaceBody = slice (body reuse) 1333 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 65536)
    (in0 : 131072 ≤ limits reuse (port_candidate_vbmm_17 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_86 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1333 5) s t := by
  let t := evaluate M 65536 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1333

namespace At1338

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_87 (reuse : Bool) : RegionName := "candidate_vto_copy_87"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_87 := port_candidate_vto_copy_87 reuse
  triton {
    r248_z = tl.arange($(n))
    r248_value = tl.load($(port_candidate_vindex_2) + ((((r248_z / $(512)) % $(48)) * $(576)) + (r248_z % $(512)) + $(36864)), dtype=tl.bfloat16)
    r248_value = r248_value.to(tl.float32)
    r248_value = tl.broadcast_to(r248_value, [$(n)])
    tl.store($(port_candidate_vto_copy_87) + r248_z, r248_value)
  }

private theorem exact_source (reuse : Bool) : (code 24576 reuse).surfaceBody = slice (body reuse) 1338 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 24576)
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_87 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1338 5) s t := by
  let t := evaluate M 24576 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 24576 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1338

namespace At1351

private def port_candidate_vbmm_20 (reuse : Bool) : RegionName := "candidate_vbmm_20"
private def port_candidate_vmm_25 (reuse : Bool) : RegionName := "candidate_vmm_25"
private def port_candidate_vadd_30 (reuse : Bool) : RegionName := "candidate_vadd_30"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_20 := port_candidate_vbmm_20 reuse
  let port_candidate_vmm_25 := port_candidate_vmm_25 reuse
  let port_candidate_vadd_30 := port_candidate_vadd_30 reuse
  triton {
    r250_z = tl.arange($(n))
    r250_value = (tl.load($(port_candidate_vbmm_20) + ((((r250_z / $(768)) % $(8)) * $(768)) + (((r250_z / $(48)) % $(16)) * $(48)) + (r250_z % $(48))), dtype=tl.float32) + tl.load($(port_candidate_vmm_25) + ((((r250_z / $(768)) % $(8)) * $(768)) + (((r250_z / $(48)) % $(16)) * $(48)) + (r250_z % $(48))), dtype=tl.float32))
    r250_value = r250_value.to(tl.float32)
    r250_value = tl.broadcast_to(r250_value, [$(n)])
    tl.store($(port_candidate_vadd_30) + r250_z, r250_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 1351 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 6144)
    (in0 : 6144 ≤ limits reuse (port_candidate_vbmm_20 reuse)) (in1 : 6144 ≤ limits reuse (port_candidate_vmm_25 reuse)) (out : n ≤ limits reuse (port_candidate_vadd_30 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1351 5) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1351

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1306
