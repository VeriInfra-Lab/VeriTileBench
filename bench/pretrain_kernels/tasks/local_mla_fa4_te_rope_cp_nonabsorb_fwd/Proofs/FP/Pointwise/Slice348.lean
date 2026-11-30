import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice348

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


namespace At348

private def port_candidate_vmul_21  : RegionName := "candidate_vmul_21"
private def port_candidate_vmul_22  : RegionName := "candidate_vmul_22"
private def port_candidate_vadd_7  : RegionName := "candidate_vadd_7"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmul_21 := port_candidate_vmul_21
  let port_candidate_vmul_22 := port_candidate_vmul_22
  let port_candidate_vadd_7 := port_candidate_vadd_7
  triton {
    r66_z = tl.arange($(n))
    r66_value = (tl.load($(port_candidate_vmul_21) + ((((r66_z / $(64)) % $(128)) * $(64)) + (r66_z % $(64))), dtype=tl.bfloat16) + tl.load($(port_candidate_vmul_22) + ((((r66_z / $(64)) % $(128)) * $(64)) + (r66_z % $(64))), dtype=tl.bfloat16))
    r66_value = r66_value.to(tl.bfloat16)
    r66_value = tl.broadcast_to(r66_value, [$(n)])
    tl.store($(port_candidate_vadd_7) + r66_z, r66_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 348 5 := by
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
    (in0 : 8192 ≤ limits (port_candidate_vmul_21)) (in1 : 8192 ≤ limits (port_candidate_vmul_22)) (out : n ≤ limits (port_candidate_vadd_7)) :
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
    ∃ t, Trace (model M) limits (slice body 348 5) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At348

namespace At353

private def port_candidate_vto_copy_23  : RegionName := "candidate_vto_copy_23"
private def port_candidate_vadd_7  : RegionName := "candidate_vadd_7"
private def port_candidate_vcat_5  : RegionName := "candidate_vcat_5"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vto_copy_23 := port_candidate_vto_copy_23
  let port_candidate_vadd_7 := port_candidate_vadd_7
  let port_candidate_vcat_5 := port_candidate_vcat_5
  triton {
    r67_z = tl.arange($(n))
    r67_value = tl.where((r67_z % $(320)) < $(256), tl.load($(port_candidate_vto_copy_23) + ((((((((r67_z / $(320)) % $(128)) * $(256)) + ((r67_z % $(320)) - $(0))) / $(256)) % $(128)) * $(256)) + (((((r67_z / $(320)) % $(128)) * $(256)) + ((r67_z % $(320)) - $(0))) % $(256))), dtype=tl.bfloat16), tl.load($(port_candidate_vadd_7) + ((((((((r67_z / $(320)) % $(128)) * $(64)) + ((r67_z % $(320)) - $(256))) / $(64)) % $(128)) * $(64)) + (((((r67_z / $(320)) % $(128)) * $(64)) + ((r67_z % $(320)) - $(256))) % $(64))), dtype=tl.bfloat16))
    r67_value = r67_value.to(tl.bfloat16)
    r67_value = tl.broadcast_to(r67_value, [$(n)])
    tl.store($(port_candidate_vcat_5) + r67_z, r67_value)
  }

private theorem exact_source  : (code 40960).surfaceBody = slice body 353 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 40960)
    (in0 : 32768 ≤ limits (port_candidate_vto_copy_23)) (in1 : 8192 ≤ limits (port_candidate_vadd_7)) (out : n ≤ limits (port_candidate_vcat_5)) :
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
    Trace (model M) limits (slice body 353 5) s (evaluate M 40960 s).val := by
  exact pin ⟨(evaluate M 40960 s).property,
    safe M 40960 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ exact_source

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 353 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At353

namespace At371

private def port_candidate_vmm_1  : RegionName := "candidate_vmm_1"
private def port_candidate_vadd_6  : RegionName := "candidate_vadd_6"
private def port_candidate_vcat_6  : RegionName := "candidate_vcat_6"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1
  let port_candidate_vadd_6 := port_candidate_vadd_6
  let port_candidate_vcat_6 := port_candidate_vcat_6
  triton {
    r71_z = tl.arange($(n))
    r71_value = tl.where((r71_z % $(192)) < $(128), tl.load($(port_candidate_vmm_1) + ((((((((r71_z / $(1536)) % $(32)) * $(1024)) + (((r71_z / $(192)) % $(8)) * $(128)) + ((r71_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r71_z / $(1536)) % $(32)) * $(1024)) + (((r71_z / $(192)) % $(8)) * $(128)) + ((r71_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r71_z / $(1536)) % $(32)) * $(1024)) + (((r71_z / $(192)) % $(8)) * $(128)) + ((r71_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vadd_6) + ((((((((r71_z / $(1536)) % $(32)) * $(512)) + (((r71_z / $(192)) % $(8)) * $(64)) + ((r71_z % $(192)) - $(128))) / $(512)) % $(128)) * $(512)) + (((((((r71_z / $(1536)) % $(32)) * $(512)) + (((r71_z / $(192)) % $(8)) * $(64)) + ((r71_z % $(192)) - $(128))) / $(64)) % $(8)) * $(64)) + (((((r71_z / $(1536)) % $(32)) * $(512)) + (((r71_z / $(192)) % $(8)) * $(64)) + ((r71_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r71_value = r71_value.to(tl.bfloat16)
    r71_value = tl.broadcast_to(r71_value, [$(n)])
    tl.store($(port_candidate_vcat_6) + r71_z, r71_value)
  }

private theorem exact_source  : (code 49152).surfaceBody = slice body 371 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 49152)
    (in0 : 196608 ≤ limits (port_candidate_vmm_1)) (in1 : 65536 ≤ limits (port_candidate_vadd_6)) (out : n ≤ limits (port_candidate_vcat_6)) :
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
    Trace (model M) limits (slice body 371 5) s (evaluate M 49152 s).val := by
  let t := evaluate M 49152 s
  exact pin ⟨t.property, safe M 49152 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 371 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At371

namespace At376

private def port_candidate_vbmm_2  : RegionName := "candidate_vbmm_2"
private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vcat_7  : RegionName := "candidate_vcat_7"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_2 := port_candidate_vbmm_2
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vcat_7 := port_candidate_vcat_7
  triton {
    r72_z = tl.arange($(n))
    r72_value = tl.where((r72_z % $(192)) < $(128), tl.load($(port_candidate_vbmm_2) + ((((((((r72_z / $(1536)) % $(128)) * $(1024)) + (((r72_z / $(192)) % $(8)) * $(128)) + ((r72_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1024)) + (((((((r72_z / $(1536)) % $(128)) * $(1024)) + (((r72_z / $(192)) % $(8)) * $(128)) + ((r72_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r72_z / $(1536)) % $(128)) * $(1024)) + (((r72_z / $(192)) % $(8)) * $(128)) + ((r72_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vindex_2) + ((((r72_z / $(1536)) % $(128)) * $(320)) + ((((r72_z % $(192)) - $(128)) + $(256)) % $(320))), dtype=tl.bfloat16))
    r72_value = r72_value.to(tl.bfloat16)
    r72_value = tl.broadcast_to(r72_value, [$(n)])
    tl.store($(port_candidate_vcat_7) + r72_z, r72_value)
  }

private theorem exact_source  : (code 196608).surfaceBody = slice body 376 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 196608)
    (in0 : 131072 ≤ limits (port_candidate_vbmm_2)) (in1 : 40960 ≤ limits (port_candidate_vindex_2)) (out : n ≤ limits (port_candidate_vcat_7)) :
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
    Trace (model M) limits (slice body 376 5) s (evaluate M 196608 s).val := by
  let t := evaluate M 196608 s
  exact pin ⟨t.property, safe M 196608 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 376 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At376

namespace At381

private def port_candidate_vcat_6  : RegionName := "candidate_vcat_6"
private def port_candidate_vto_copy_29  : RegionName := "candidate_vto_copy_29"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_6 := port_candidate_vcat_6
  let port_candidate_vto_copy_29 := port_candidate_vto_copy_29
  triton {
    r73_z = tl.arange($(n))
    r73_value = tl.load($(port_candidate_vcat_6) + ((((r73_z / $(192)) % $(12)) * $(1536)) + (((r73_z / $(2304)) % $(8)) * $(192)) + (r73_z % $(192))), dtype=tl.bfloat16)
    r73_value = r73_value.to(tl.float32)
    r73_value = tl.broadcast_to(r73_value, [$(n)])
    tl.store($(port_candidate_vto_copy_29) + r73_z, r73_value)
  }

private theorem exact_source  : (code 18432).surfaceBody = slice body 381 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 18432)
    (in0 : 49152 ≤ limits (port_candidate_vcat_6)) (out : n ≤ limits (port_candidate_vto_copy_29)) :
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
    Trace (model M) limits (slice body 381 5) s (evaluate M 18432 s).val := by
  let t := evaluate M 18432 s
  exact pin ⟨t.property, safe M 18432 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 381 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At381

namespace At386

private def port_candidate_vcat_7  : RegionName := "candidate_vcat_7"
private def port_candidate_vto_copy_30  : RegionName := "candidate_vto_copy_30"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_7 := port_candidate_vcat_7
  let port_candidate_vto_copy_30 := port_candidate_vto_copy_30
  triton {
    r74_z = tl.arange($(n))
    r74_value = tl.load($(port_candidate_vcat_7) + ((((r74_z / $(192)) % $(12)) * $(1536)) + (((r74_z / $(2304)) % $(8)) * $(192)) + (r74_z % $(192))), dtype=tl.bfloat16)
    r74_value = r74_value.to(tl.float32)
    r74_value = tl.broadcast_to(r74_value, [$(n)])
    tl.store($(port_candidate_vto_copy_30) + r74_z, r74_value)
  }

private theorem exact_source  : (code 18432).surfaceBody = slice body 386 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 18432)
    (in0 : 196608 ≤ limits (port_candidate_vcat_7)) (out : n ≤ limits (port_candidate_vto_copy_30)) :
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
    Trace (model M) limits (slice body 386 5) s (evaluate M 18432 s).val := by
  let t := evaluate M 18432 s
  exact pin ⟨t.property, safe M 18432 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 386 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

end At386

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice348
