import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.FirstPanel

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


namespace At399

private def port_candidate_vbmm_3 (reuse : Bool) : RegionName := "candidate_vbmm_3"
private def port_candidate_vmm_3 (reuse : Bool) : RegionName := "candidate_vmm_3"
private def port_candidate_vadd_8 (reuse : Bool) : RegionName := "candidate_vadd_8"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_3 := port_candidate_vbmm_3 reuse
  let port_candidate_vmm_3 := port_candidate_vmm_3 reuse
  let port_candidate_vadd_8 := port_candidate_vadd_8 reuse
  triton {
    r76_z = tl.arange($(n))
    r76_value = (tl.load($(port_candidate_vbmm_3) + ((((r76_z / $(144)) % $(8)) * $(144)) + (((r76_z / $(12)) % $(12)) * $(12)) + (r76_z % $(12))), dtype=tl.float32) + tl.load($(port_candidate_vmm_3) + ((((r76_z / $(144)) % $(8)) * $(144)) + (((r76_z / $(12)) % $(12)) * $(12)) + (r76_z % $(12))), dtype=tl.float32))
    r76_value = r76_value.to(tl.float32)
    r76_value = tl.broadcast_to(r76_value, [$(n)])
    tl.store($(port_candidate_vadd_8) + r76_z, r76_value)
  }

private theorem exact_source (reuse : Bool) : (code 1152 reuse).surfaceBody = slice (body reuse) 399 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 1152)
    (in0 : 1152 ≤ limits reuse (port_candidate_vbmm_3 reuse)) (in1 : 1152 ≤ limits reuse (port_candidate_vmm_3 reuse)) (out : n ≤ limits reuse (port_candidate_vadd_8 reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 399 5) s
      (evaluate M 1152 reuse s).val := by
  let t := evaluate M 1152 reuse s
  exact pin ⟨t.property, safe M 1152 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 399 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At399

namespace At404

private def port_candidate_vadd_8 (reuse : Bool) : RegionName := "candidate_vadd_8"
private def port_candidate_vmul_23 (reuse : Bool) : RegionName := "candidate_vmul_23"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_8 := port_candidate_vadd_8 reuse
  let port_candidate_vmul_23 := port_candidate_vmul_23 reuse
  triton {
    r77_z = tl.arange($(n))
    r77_value = (tl.load($(port_candidate_vadd_8) + ((((r77_z / $(144)) % $(8)) * $(144)) + (((r77_z / $(12)) % $(12)) * $(12)) + (r77_z % $(12))), dtype=tl.float32) * 0.07216878364870322)
    r77_value = r77_value.to(tl.float32)
    r77_value = tl.broadcast_to(r77_value, [$(n)])
    tl.store($(port_candidate_vmul_23) + r77_z, r77_value)
  }

private theorem exact_source (reuse : Bool) : (code 1152 reuse).surfaceBody = slice (body reuse) 404 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 1152)
    (in0 : 1152 ≤ limits reuse (port_candidate_vadd_8 reuse)) (out : n ≤ limits reuse (port_candidate_vmul_23 reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 404 5) s
      (evaluate M 1152 reuse s).val := by
  let t := evaluate M 1152 reuse s
  exact pin ⟨t.property, safe M 1152 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 404 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At404

namespace At409

private def port_candidate_vadd_9 (reuse : Bool) : RegionName := "candidate_vadd_9"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_9 := port_candidate_vadd_9 reuse
  triton {
    r78_z = tl.arange($(n))
    r78_value = (tl.cast(r78_z, tl.int64) + tl.full([], $(12), dtype=tl.int64))
    r78_value = tl.broadcast_to(r78_value, [$(n)])
    tl.store($(port_candidate_vadd_9) + r78_z, r78_value)
  }

private theorem exact_source (reuse : Bool) : (code 12 reuse).surfaceBody = slice (body reuse) 409 4 := by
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
     (out : n ≤ limits reuse (port_candidate_vadd_9 reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 409 4) s
      (evaluate M 12 reuse s).val := by
  let t := evaluate M 12 reuse s
  exact pin ⟨t.property, safe M 12 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 409 4) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At409

namespace At413

private def port_candidate_vadd_9 (reuse : Bool) : RegionName := "candidate_vadd_9"
private def port_candidate_vsub_9 (reuse : Bool) : RegionName := "candidate_vsub_9"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_9 := port_candidate_vadd_9 reuse
  let port_candidate_vsub_9 := port_candidate_vsub_9 reuse
  triton {
    r79_z = tl.arange($(n))
    r79_value = (tl.load($(port_candidate_vadd_9) + r79_z, dtype=tl.int64) - tl.full([], $(12), dtype=tl.int64))
    r79_value = tl.broadcast_to(r79_value, [$(n)])
    tl.store($(port_candidate_vsub_9) + r79_z, r79_value)
  }

private theorem exact_source (reuse : Bool) : (code 12 reuse).surfaceBody = slice (body reuse) 413 4 := by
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
    (in0 : 12 ≤ limits reuse (port_candidate_vadd_9 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_9 reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 413 4) s
      (evaluate M 12 reuse s).val := by
  let t := evaluate M 12 reuse s
  exact pin ⟨t.property, safe M 12 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 413 4) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At413

namespace At417

private def port_candidate_vsub_9 (reuse : Bool) : RegionName := "candidate_vsub_9"
private def port_candidate_vgt (reuse : Bool) : RegionName := "candidate_vgt"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_9 := port_candidate_vsub_9 reuse
  let port_candidate_vgt := port_candidate_vgt reuse
  triton {
    r80_z = tl.arange($(n))
    r80_value = (tl.cast((r80_z % $(12)), tl.int64) > tl.load($(port_candidate_vsub_9) + ((r80_z / $(12)) % $(12)), dtype=tl.int64))
    r80_value = tl.broadcast_to(r80_value, [$(n)])
    tl.store($(port_candidate_vgt) + r80_z, r80_value)
  }

private theorem exact_source (reuse : Bool) : (code 144 reuse).surfaceBody = slice (body reuse) 417 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 144)
    (in0 : 12 ≤ limits reuse (port_candidate_vsub_9 reuse)) (out : n ≤ limits reuse (port_candidate_vgt reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 417 4) s
      (evaluate M 144 reuse s).val := by
  let t := evaluate M 144 reuse s
  exact pin ⟨t.property, safe M 144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 417 4) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At417

namespace At421

private def port_candidate_vgt (reuse : Bool) : RegionName := "candidate_vgt"
private def port_candidate_vmul_23 (reuse : Bool) : RegionName := "candidate_vmul_23"
private def port_candidate_vmasked_fill (reuse : Bool) : RegionName := "candidate_vmasked_fill"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt := port_candidate_vgt reuse
  let port_candidate_vmul_23 := port_candidate_vmul_23 reuse
  let port_candidate_vmasked_fill := port_candidate_vmasked_fill reuse
  triton {
    r81_z = tl.arange($(n))
    r81_value = tl.where(tl.load($(port_candidate_vgt) + ((((r81_z / $(12)) % $(12)) * $(12)) + (r81_z % $(12))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_23) + ((((r81_z / $(144)) % $(8)) * $(144)) + (((r81_z / $(12)) % $(12)) * $(12)) + (r81_z % $(12))), dtype=tl.float32))
    r81_value = r81_value.to(tl.float32)
    r81_value = tl.broadcast_to(r81_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill) + r81_z, r81_value)
  }

private theorem exact_source (reuse : Bool) : (code 1152 reuse).surfaceBody = slice (body reuse) 421 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 1152)
    (in0 : 144 ≤ limits reuse (port_candidate_vgt reuse)) (in1 : 1152 ≤ limits reuse (port_candidate_vmul_23 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 421 5) s
      (evaluate M 1152 reuse s).val := by
  let t := evaluate M 1152 reuse s
  exact pin ⟨t.property, safe M 1152 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 421 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At421

namespace At426

private def port_candidate_vmasked_fill (reuse : Bool) : RegionName := "candidate_vmasked_fill"
private def port_candidate_vsoftmax (reuse : Bool) : RegionName := "candidate_vsoftmax"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill := port_candidate_vmasked_fill reuse
  let port_candidate_vsoftmax := port_candidate_vsoftmax reuse
  triton {
    r82_z = tl.arange($(n))
    r82_lane = tl.arange($(12))
    r82_row_values = tl.load($(port_candidate_vmasked_fill) + ((((r82_z[:, None] / $(144)) % $(8)) * $(144)) + (((r82_z[:, None] / $(12)) % $(12)) * $(12)) + (r82_lane[None, :] % $(12))), dtype=tl.float32)
    r82_maximum = tl.max(r82_row_values, axis=1, keep_dims=true)
    r82_weights = tl.exp(r82_row_values - r82_maximum)
    r82_total = tl.sum(r82_weights, axis=1)
    r82_maximum = tl.max(r82_row_values, axis=1)
    r82_value = tl.exp(tl.load($(port_candidate_vmasked_fill) + ((((r82_z / $(144)) % $(8)) * $(144)) + (((r82_z / $(12)) % $(12)) * $(12)) + (r82_z % $(12))), dtype=tl.float32) - r82_maximum) / r82_total
    r82_value = r82_value.to(tl.float32)
    r82_value = tl.broadcast_to(r82_value, [$(n)])
    tl.store($(port_candidate_vsoftmax) + r82_z, r82_value)
  }

private theorem exact_source (reuse : Bool) : (code 1152 reuse).surfaceBody = slice (body reuse) 426 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 1152)
    (in0 : 1152 ≤ limits reuse (port_candidate_vmasked_fill reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 426 11) s
      (evaluate M 1152 reuse s).val := by
  let t := evaluate M 1152 reuse s
  exact pin ⟨t.property, safe M 1152 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 426 11) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At426

namespace At437

private def port_candidate_vsoftmax (reuse : Bool) : RegionName := "candidate_vsoftmax"
private def port_candidate_vto_copy_33 (reuse : Bool) : RegionName := "candidate_vto_copy_33"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax := port_candidate_vsoftmax reuse
  let port_candidate_vto_copy_33 := port_candidate_vto_copy_33 reuse
  triton {
    r83_z = tl.arange($(n))
    r83_value = tl.load($(port_candidate_vsoftmax) + ((((r83_z / $(144)) % $(8)) * $(144)) + (((r83_z / $(12)) % $(12)) * $(12)) + (r83_z % $(12))), dtype=tl.float32)
    r83_value = r83_value.to(tl.bfloat16)
    r83_value = tl.broadcast_to(r83_value, [$(n)])
    tl.store($(port_candidate_vto_copy_33) + r83_z, r83_value)
  }

private theorem exact_source (reuse : Bool) : (code 1152 reuse).surfaceBody = slice (body reuse) 437 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 1152)
    (in0 : 1152 ≤ limits reuse (port_candidate_vsoftmax reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_33 reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 437 5) s
      (evaluate M 1152 reuse s).val := by
  let t := evaluate M 1152 reuse s
  exact pin ⟨t.property, safe M 1152 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 437 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At437

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.FirstPanel
