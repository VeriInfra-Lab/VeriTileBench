import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1057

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


namespace At1057

private def port_candidate_vadd_6 (reuse : Bool) : RegionName := "candidate_vadd_6"
private def port_candidate_vto_copy_69 (reuse : Bool) : RegionName := "candidate_vto_copy_69"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_6 := port_candidate_vadd_6 reuse
  let port_candidate_vto_copy_69 := port_candidate_vto_copy_69 reuse
  triton {
    r196_z = tl.arange($(n))
    r196_value = tl.load($(port_candidate_vadd_6) + ((((r196_z / $(64)) % $(16)) * $(512)) + (((r196_z / $(1024)) % $(8)) * $(64)) + (r196_z % $(64)) + $(40960)), dtype=tl.bfloat16)
    r196_value = r196_value.to(tl.float32)
    r196_value = tl.broadcast_to(r196_value, [$(n)])
    tl.store($(port_candidate_vto_copy_69) + r196_z, r196_value)
  }

private theorem exact_source (reuse : Bool) : (code 8192 reuse).surfaceBody = slice (body reuse) 1057 5 := by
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
    (in0 : 65536 ≤ limits reuse (port_candidate_vadd_6 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_69 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1057 5) s t := by
  let t := evaluate M 8192 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1057

namespace At1062

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_70 (reuse : Bool) : RegionName := "candidate_vto_copy_70"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_70 := port_candidate_vto_copy_70 reuse
  triton {
    r197_z = tl.arange($(n))
    r197_value = tl.load($(port_candidate_vindex_2) + ((((r197_z / $(64)) % $(32)) * $(576)) + (r197_z % $(64)) + $(37376)), dtype=tl.bfloat16)
    r197_value = r197_value.to(tl.float32)
    r197_value = tl.broadcast_to(r197_value, [$(n)])
    tl.store($(port_candidate_vto_copy_70) + r197_z, r197_value)
  }

private theorem exact_source (reuse : Bool) : (code 2048 reuse).surfaceBody = slice (body reuse) 1062 5 := by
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
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_70 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1062 5) s t := by
  let t := evaluate M 2048 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1062

namespace At1071

private def port_candidate_vbmm_12 (reuse : Bool) : RegionName := "candidate_vbmm_12"
private def port_candidate_vto_copy_71 (reuse : Bool) : RegionName := "candidate_vto_copy_71"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_12 := port_candidate_vbmm_12 reuse
  let port_candidate_vto_copy_71 := port_candidate_vto_copy_71 reuse
  triton {
    r199_z = tl.arange($(n))
    r199_value = tl.load($(port_candidate_vbmm_12) + ((((r199_z / $(8192)) % $(8)) * $(16384)) + (((r199_z / $(512)) % $(16)) * $(512)) + (r199_z % $(512)) + $(8192)), dtype=tl.bfloat16)
    r199_value = r199_value.to(tl.float32)
    r199_value = tl.broadcast_to(r199_value, [$(n)])
    tl.store($(port_candidate_vto_copy_71) + r199_z, r199_value)
  }

private theorem exact_source (reuse : Bool) : (code 65536 reuse).surfaceBody = slice (body reuse) 1071 5 := by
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
    (in0 : 131072 ≤ limits reuse (port_candidate_vbmm_12 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_71 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1071 5) s t := by
  let t := evaluate M 65536 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1071

namespace At1076

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_72 (reuse : Bool) : RegionName := "candidate_vto_copy_72"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_72 := port_candidate_vto_copy_72 reuse
  triton {
    r200_z = tl.arange($(n))
    r200_value = tl.load($(port_candidate_vindex_2) + ((((r200_z / $(512)) % $(32)) * $(576)) + (r200_z % $(512)) + $(36864)), dtype=tl.bfloat16)
    r200_value = r200_value.to(tl.float32)
    r200_value = tl.broadcast_to(r200_value, [$(n)])
    tl.store($(port_candidate_vto_copy_72) + r200_z, r200_value)
  }

private theorem exact_source (reuse : Bool) : (code 16384 reuse).surfaceBody = slice (body reuse) 1076 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 16384)
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_72 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1076 5) s t := by
  let t := evaluate M 16384 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 16384 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1076

namespace At1089

private def port_candidate_vbmm_15 (reuse : Bool) : RegionName := "candidate_vbmm_15"
private def port_candidate_vmm_19 (reuse : Bool) : RegionName := "candidate_vmm_19"
private def port_candidate_vadd_24 (reuse : Bool) : RegionName := "candidate_vadd_24"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_15 := port_candidate_vbmm_15 reuse
  let port_candidate_vmm_19 := port_candidate_vmm_19 reuse
  let port_candidate_vadd_24 := port_candidate_vadd_24 reuse
  triton {
    r202_z = tl.arange($(n))
    r202_value = (tl.load($(port_candidate_vbmm_15) + ((((r202_z / $(512)) % $(8)) * $(512)) + (((r202_z / $(32)) % $(16)) * $(32)) + (r202_z % $(32))), dtype=tl.float32) + tl.load($(port_candidate_vmm_19) + ((((r202_z / $(512)) % $(8)) * $(512)) + (((r202_z / $(32)) % $(16)) * $(32)) + (r202_z % $(32))), dtype=tl.float32))
    r202_value = r202_value.to(tl.float32)
    r202_value = tl.broadcast_to(r202_value, [$(n)])
    tl.store($(port_candidate_vadd_24) + r202_z, r202_value)
  }

private theorem exact_source (reuse : Bool) : (code 4096 reuse).surfaceBody = slice (body reuse) 1089 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4096)
    (in0 : 4096 ≤ limits reuse (port_candidate_vbmm_15 reuse)) (in1 : 4096 ≤ limits reuse (port_candidate_vmm_19 reuse)) (out : n ≤ limits reuse (port_candidate_vadd_24 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1089 5) s t := by
  let t := evaluate M 4096 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1089

namespace At1094

private def port_candidate_vadd_24 (reuse : Bool) : RegionName := "candidate_vadd_24"
private def port_candidate_vmul_31 (reuse : Bool) : RegionName := "candidate_vmul_31"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_24 := port_candidate_vadd_24 reuse
  let port_candidate_vmul_31 := port_candidate_vmul_31 reuse
  triton {
    r203_z = tl.arange($(n))
    r203_value = (tl.load($(port_candidate_vadd_24) + ((((r203_z / $(512)) % $(8)) * $(512)) + (((r203_z / $(32)) % $(16)) * $(32)) + (r203_z % $(32))), dtype=tl.float32) * 0.07216878364870322)
    r203_value = r203_value.to(tl.float32)
    r203_value = tl.broadcast_to(r203_value, [$(n)])
    tl.store($(port_candidate_vmul_31) + r203_z, r203_value)
  }

private theorem exact_source (reuse : Bool) : (code 4096 reuse).surfaceBody = slice (body reuse) 1094 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 4096)
    (in0 : 4096 ≤ limits reuse (port_candidate_vadd_24 reuse)) (out : n ≤ limits reuse (port_candidate_vmul_31 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1094 5) s t := by
  let t := evaluate M 4096 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1094

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1057
