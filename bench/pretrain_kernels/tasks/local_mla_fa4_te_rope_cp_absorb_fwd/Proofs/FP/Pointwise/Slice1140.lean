import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1140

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


namespace At1140

private def port_candidate_vmm_16 (reuse : Bool) : RegionName := "candidate_vmm_16"
private def port_candidate_vmm_18 (reuse : Bool) : RegionName := "candidate_vmm_18"
private def port_candidate_vmm_20 (reuse : Bool) : RegionName := "candidate_vmm_20"
private def port_candidate_vcat_8 (reuse : Bool) : RegionName := if reuse then "candidate_vcat_10" else "candidate_vcat_8"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_16 := port_candidate_vmm_16 reuse
  let port_candidate_vmm_18 := port_candidate_vmm_18 reuse
  let port_candidate_vmm_20 := port_candidate_vmm_20 reuse
  let port_candidate_vcat_8 := port_candidate_vcat_8 reuse
  triton {
    r211_z = tl.arange($(n))
    r211_value = tl.where(((r211_z / $(4096)) % $(32)) < $(12), tl.load($(port_candidate_vmm_16) + (((((((r211_z / $(512)) % $(8)) * $(12)) + (((r211_z / $(4096)) % $(32)) - $(0))) % $(96)) * $(512)) + (r211_z % $(512))), dtype=tl.bfloat16), tl.where(((r211_z / $(4096)) % $(32)) < $(16), tl.load($(port_candidate_vmm_18) + (((((((r211_z / $(512)) % $(8)) * $(4)) + (((r211_z / $(4096)) % $(32)) - $(12))) % $(32)) * $(512)) + (r211_z % $(512))), dtype=tl.bfloat16), tl.load($(port_candidate_vmm_20) + (((((((r211_z / $(512)) % $(8)) * $(16)) + (((r211_z / $(4096)) % $(32)) - $(16))) % $(128)) * $(512)) + (r211_z % $(512))), dtype=tl.bfloat16)))
    r211_value = r211_value.to(tl.bfloat16)
    r211_value = tl.broadcast_to(r211_value, [$(n)])
    tl.store($(port_candidate_vcat_8) + r211_z, r211_value)
  }

private theorem exact_source (reuse : Bool) : (code 131072 reuse).surfaceBody = slice (body reuse) 1140 5 := by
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
    (in0 : 49152 ≤ limits reuse (port_candidate_vmm_16 reuse)) (in1 : 16384 ≤ limits reuse (port_candidate_vmm_18 reuse)) (in2 : 65536 ≤ limits reuse (port_candidate_vmm_20 reuse)) (out : n ≤ limits reuse (port_candidate_vcat_8 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1140 5) s t := by
  let t := evaluate M 131072 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 131072 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1140

namespace At1153

private def port_candidate_vadd_6 (reuse : Bool) : RegionName := "candidate_vadd_6"
private def port_candidate_vto_copy_74 (reuse : Bool) : RegionName := "candidate_vto_copy_74"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_6 := port_candidate_vadd_6 reuse
  let port_candidate_vto_copy_74 := port_candidate_vto_copy_74 reuse
  triton {
    r214_z = tl.arange($(n))
    r214_value = tl.load($(port_candidate_vadd_6) + ((((r214_z / $(64)) % $(12)) * $(512)) + (((r214_z / $(768)) % $(8)) * $(64)) + (r214_z % $(64)) + $(49152)), dtype=tl.bfloat16)
    r214_value = r214_value.to(tl.float32)
    r214_value = tl.broadcast_to(r214_value, [$(n)])
    tl.store($(port_candidate_vto_copy_74) + r214_z, r214_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 1153 5 := by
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
    (in0 : 65536 ≤ limits reuse (port_candidate_vadd_6 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_74 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1153 5) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1153

namespace At1158

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_75 (reuse : Bool) : RegionName := "candidate_vto_copy_75"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_75 := port_candidate_vto_copy_75 reuse
  triton {
    r215_z = tl.arange($(n))
    r215_value = tl.load($(port_candidate_vindex_2) + ((((r215_z / $(64)) % $(36)) * $(576)) + (r215_z % $(64)) + $(512)), dtype=tl.bfloat16)
    r215_value = r215_value.to(tl.float32)
    r215_value = tl.broadcast_to(r215_value, [$(n)])
    tl.store($(port_candidate_vto_copy_75) + r215_z, r215_value)
  }

private theorem exact_source (reuse : Bool) : (code 2304 reuse).surfaceBody = slice (body reuse) 1158 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 2304)
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_75 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1158 5) s t := by
  let t := evaluate M 2304 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2304 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1158

namespace At1167

private def port_candidate_vbmm_17 (reuse : Bool) : RegionName := "candidate_vbmm_17"
private def port_candidate_vto_copy_76 (reuse : Bool) : RegionName := "candidate_vto_copy_76"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_17 := port_candidate_vbmm_17 reuse
  let port_candidate_vto_copy_76 := port_candidate_vto_copy_76 reuse
  triton {
    r217_z = tl.arange($(n))
    r217_value = tl.load($(port_candidate_vbmm_17) + ((((r217_z / $(6144)) % $(8)) * $(16384)) + (((r217_z / $(512)) % $(12)) * $(512)) + (r217_z % $(512))), dtype=tl.bfloat16)
    r217_value = r217_value.to(tl.float32)
    r217_value = tl.broadcast_to(r217_value, [$(n)])
    tl.store($(port_candidate_vto_copy_76) + r217_z, r217_value)
  }

private theorem exact_source (reuse : Bool) : (code 49152 reuse).surfaceBody = slice (body reuse) 1167 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 49152)
    (in0 : 131072 ≤ limits reuse (port_candidate_vbmm_17 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_76 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1167 5) s t := by
  let t := evaluate M 49152 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 49152 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1167

namespace At1172

private def port_candidate_vindex_2 (reuse : Bool) : RegionName := "candidate_vindex_2"
private def port_candidate_vto_copy_77 (reuse : Bool) : RegionName := "candidate_vto_copy_77"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_2 := port_candidate_vindex_2 reuse
  let port_candidate_vto_copy_77 := port_candidate_vto_copy_77 reuse
  triton {
    r218_z = tl.arange($(n))
    r218_value = tl.load($(port_candidate_vindex_2) + ((((r218_z / $(512)) % $(36)) * $(576)) + (r218_z % $(512))), dtype=tl.bfloat16)
    r218_value = r218_value.to(tl.float32)
    r218_value = tl.broadcast_to(r218_value, [$(n)])
    tl.store($(port_candidate_vto_copy_77) + r218_z, r218_value)
  }

private theorem exact_source (reuse : Bool) : (code 18432 reuse).surfaceBody = slice (body reuse) 1172 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 18432)
    (in0 : 73728 ≤ limits reuse (port_candidate_vindex_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_77 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1172 5) s t := by
  let t := evaluate M 18432 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 18432 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1172

namespace At1185

private def port_candidate_vbmm_18 (reuse : Bool) : RegionName := "candidate_vbmm_18"
private def port_candidate_vmm_21 (reuse : Bool) : RegionName := "candidate_vmm_21"
private def port_candidate_vadd_26 (reuse : Bool) : RegionName := "candidate_vadd_26"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_18 := port_candidate_vbmm_18 reuse
  let port_candidate_vmm_21 := port_candidate_vmm_21 reuse
  let port_candidate_vadd_26 := port_candidate_vadd_26 reuse
  triton {
    r220_z = tl.arange($(n))
    r220_value = (tl.load($(port_candidate_vbmm_18) + ((((r220_z / $(432)) % $(8)) * $(432)) + (((r220_z / $(36)) % $(12)) * $(36)) + (r220_z % $(36))), dtype=tl.float32) + tl.load($(port_candidate_vmm_21) + ((((r220_z / $(432)) % $(8)) * $(432)) + (((r220_z / $(36)) % $(12)) * $(36)) + (r220_z % $(36))), dtype=tl.float32))
    r220_value = r220_value.to(tl.float32)
    r220_value = tl.broadcast_to(r220_value, [$(n)])
    tl.store($(port_candidate_vadd_26) + r220_z, r220_value)
  }

private theorem exact_source (reuse : Bool) : (code 3456 reuse).surfaceBody = slice (body reuse) 1185 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 3456)
    (in0 : 3456 ≤ limits reuse (port_candidate_vbmm_18 reuse)) (in1 : 3456 ≤ limits reuse (port_candidate_vmm_21 reuse)) (out : n ≤ limits reuse (port_candidate_vadd_26 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1185 5) s t := by
  let t := evaluate M 3456 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 3456 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1185

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1140
