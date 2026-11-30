import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice547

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


namespace At547

private def port_candidate_vbmm_2 (reuse : Bool) : RegionName := "candidate_vbmm_2"
private def port_candidate_vto_copy_41 (reuse : Bool) : RegionName := "candidate_vto_copy_41"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_2 := port_candidate_vbmm_2 reuse
  let port_candidate_vto_copy_41 := port_candidate_vto_copy_41 reuse
  triton {
    r103_z = tl.arange($(n))
    r103_value = tl.load($(port_candidate_vbmm_2) + ((((r103_z / $(8192)) % $(8)) * $(16384)) + (((r103_z / $(512)) % $(16)) * $(512)) + (r103_z % $(512)) + $(8192)), dtype=tl.bfloat16)
    r103_value = r103_value.to(tl.float32)
    r103_value = tl.broadcast_to(r103_value, [$(n)])
    tl.store($(port_candidate_vto_copy_41) + r103_z, r103_value)
  }

private theorem exact_source (reuse : Bool) : (code 65536 reuse).surfaceBody = slice (body reuse) 547 5 := by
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
    (in0 : 131072 ≤ limits reuse (port_candidate_vbmm_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_41 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 547 5) s t := by
  let t := evaluate M 65536 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At547

namespace At552

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_42 (reuse : Bool) : RegionName := "candidate_vto_copy_42"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_42 := port_candidate_vto_copy_42 reuse
  triton {
    r104_z = tl.arange($(n))
    r104_value = tl.load($(port_candidate_vindex_2) + ((((r104_z / $(512)) % $(16)) * $(576)) + (r104_z % $(512)) + $(36864)), dtype=tl.bfloat16)
    r104_value = r104_value.to(tl.float32)
    r104_value = tl.broadcast_to(r104_value, [$(n)])
    tl.store($(port_candidate_vto_copy_42) + r104_z, r104_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 552 5 := by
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
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_42 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 552 5) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At552

namespace At565

private def port_candidate_vbmm_5 (reuse : Bool) : RegionName := "candidate_vbmm_5"
private def port_candidate_vmm_7 (reuse : Bool) : RegionName := "candidate_vmm_7"
private def port_candidate_vadd_12 (reuse : Bool) : RegionName := "candidate_vadd_12"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_5 := port_candidate_vbmm_5 reuse
  let port_candidate_vmm_7 := port_candidate_vmm_7 reuse
  let port_candidate_vadd_12 := port_candidate_vadd_12 reuse
  triton {
    r106_z = tl.arange($(n))
    r106_value = (tl.load($(port_candidate_vbmm_5) + ((((r106_z / $(256)) % $(8)) * $(256)) + (((r106_z / $(16)) % $(16)) * $(16)) + (r106_z % $(16))), dtype=tl.float32) + tl.load($(port_candidate_vmm_7) + ((((r106_z / $(256)) % $(8)) * $(256)) + (((r106_z / $(16)) % $(16)) * $(16)) + (r106_z % $(16))), dtype=tl.float32))
    r106_value = r106_value.to(tl.float32)
    r106_value = tl.broadcast_to(r106_value, [$(n)])
    tl.store($(port_candidate_vadd_12) + r106_z, r106_value)
  }

private theorem exact_source (reuse : Bool) : (code 2048 reuse).surfaceBody = slice (body reuse) 565 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 2048)
    (in0 : 2048 ≤ limits reuse (port_candidate_vbmm_5 reuse)) (in1 : 2048 ≤ limits reuse (port_candidate_vmm_7 reuse)) (out : n ≤ limits reuse (port_candidate_vadd_12 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 565 5) s t := by
  let t := evaluate M 2048 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At565

namespace At570

private def port_candidate_vadd_12 (reuse : Bool) : RegionName := "candidate_vadd_12"
private def port_candidate_vmul_25 (reuse : Bool) : RegionName := "candidate_vmul_25"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_12 := port_candidate_vadd_12 reuse
  let port_candidate_vmul_25 := port_candidate_vmul_25 reuse
  triton {
    r107_z = tl.arange($(n))
    r107_value = (tl.load($(port_candidate_vadd_12) + ((((r107_z / $(256)) % $(8)) * $(256)) + (((r107_z / $(16)) % $(16)) * $(16)) + (r107_z % $(16))), dtype=tl.float32) * 0.07216878364870322)
    r107_value = r107_value.to(tl.float32)
    r107_value = tl.broadcast_to(r107_value, [$(n)])
    tl.store($(port_candidate_vmul_25) + r107_z, r107_value)
  }

private theorem exact_source (reuse : Bool) : (code 2048 reuse).surfaceBody = slice (body reuse) 570 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 2048)
    (in0 : 2048 ≤ limits reuse (port_candidate_vadd_12 reuse)) (out : n ≤ limits reuse (port_candidate_vmul_25 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 570 5) s t := by
  let t := evaluate M 2048 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At570

namespace At575

private def port_candidate_vadd_13 (reuse : Bool) : RegionName := "candidate_vadd_13"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_13 := port_candidate_vadd_13 reuse
  triton {
    r108_z = tl.arange($(n))
    r108_value = (tl.cast(r108_z, tl.int64) + tl.full([], $(16), dtype=tl.int64))
    r108_value = tl.broadcast_to(r108_value, [$(n)])
    tl.store($(port_candidate_vadd_13) + r108_z, r108_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 575 4 := by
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
     (out : n ≤ limits reuse (port_candidate_vadd_13 reuse)) :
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
theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 575 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At575

namespace At579

private def port_candidate_vadd_13 (reuse : Bool) : RegionName := "candidate_vadd_13"
private def port_candidate_vsub_11 (reuse : Bool) : RegionName := "candidate_vsub_11"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_13 := port_candidate_vadd_13 reuse
  let port_candidate_vsub_11 := port_candidate_vsub_11 reuse
  triton {
    r109_z = tl.arange($(n))
    r109_value = (tl.load($(port_candidate_vadd_13) + r109_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r109_value = tl.broadcast_to(r109_value, [$(n)])
    tl.store($(port_candidate_vsub_11) + r109_z, r109_value)
  }

private theorem exact_source (reuse : Bool) : (code 16 reuse).surfaceBody = slice (body reuse) 579 4 := by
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
    (in0 : 16 ≤ limits reuse (port_candidate_vadd_13 reuse)) (out : n ≤ limits reuse (port_candidate_vsub_11 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 579 4) s t := by
  let t := evaluate M 16 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At579

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice547
