import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice583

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


namespace At583

private def port_candidate_vsub_11 (reuse : Bool) : RegionName := "candidate_vsub_11"
private def port_candidate_vgt_2 (reuse : Bool) : RegionName := "candidate_vgt_2"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsub_11 := port_candidate_vsub_11 reuse
  let port_candidate_vgt_2 := port_candidate_vgt_2 reuse
  triton {
    r110_z = tl.arange($(n))
    r110_value = (tl.cast((r110_z % $(16)), tl.int64) > tl.load($(port_candidate_vsub_11) + ((r110_z / $(16)) % $(16)), dtype=tl.int64))
    r110_value = tl.broadcast_to(r110_value, [$(n)])
    tl.store($(port_candidate_vgt_2) + r110_z, r110_value)
  }

private theorem exact_source (reuse : Bool) : (code 256 reuse).surfaceBody = slice (body reuse) 583 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word) (fits : n ≤ 256)
    (in0 : 16 ≤ limits reuse (port_candidate_vsub_11 reuse)) (out : n ≤ limits reuse (port_candidate_vgt_2 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 583 4) s t := by
  let t := evaluate M 256 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 256 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At583

namespace At587

private def port_candidate_vgt_2 (reuse : Bool) : RegionName := "candidate_vgt_2"
private def port_candidate_vmul_25 (reuse : Bool) : RegionName := "candidate_vmul_25"
private def port_candidate_vmasked_fill_2 (reuse : Bool) : RegionName := "candidate_vmasked_fill_2"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vgt_2 := port_candidate_vgt_2 reuse
  let port_candidate_vmul_25 := port_candidate_vmul_25 reuse
  let port_candidate_vmasked_fill_2 := port_candidate_vmasked_fill_2 reuse
  triton {
    r111_z = tl.arange($(n))
    r111_value = tl.where(tl.load($(port_candidate_vgt_2) + ((((r111_z / $(16)) % $(16)) * $(16)) + (r111_z % $(16))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_25) + ((((r111_z / $(256)) % $(8)) * $(256)) + (((r111_z / $(16)) % $(16)) * $(16)) + (r111_z % $(16))), dtype=tl.float32))
    r111_value = r111_value.to(tl.float32)
    r111_value = tl.broadcast_to(r111_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_2) + r111_z, r111_value)
  }

private theorem exact_source (reuse : Bool) : (code 2048 reuse).surfaceBody = slice (body reuse) 587 5 := by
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
    (in0 : 256 ≤ limits reuse (port_candidate_vgt_2 reuse)) (in1 : 2048 ≤ limits reuse (port_candidate_vmul_25 reuse)) (out : n ≤ limits reuse (port_candidate_vmasked_fill_2 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 587 5) s t := by
  let t := evaluate M 2048 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At587

namespace At592

private def port_candidate_vmasked_fill_2 (reuse : Bool) : RegionName := "candidate_vmasked_fill_2"
private def port_candidate_vsoftmax_2 (reuse : Bool) : RegionName := "candidate_vsoftmax_2"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmasked_fill_2 := port_candidate_vmasked_fill_2 reuse
  let port_candidate_vsoftmax_2 := port_candidate_vsoftmax_2 reuse
  triton {
    r112_z = tl.arange($(n))
    r112_lane = tl.arange($(16))
    r112_row_values = tl.load($(port_candidate_vmasked_fill_2) + ((((r112_z[:, None] / $(256)) % $(8)) * $(256)) + (((r112_z[:, None] / $(16)) % $(16)) * $(16)) + (r112_lane[None, :] % $(16))), dtype=tl.float32)
    r112_maximum = tl.max(r112_row_values, axis=1, keep_dims=true)
    r112_weights = tl.exp(r112_row_values - r112_maximum)
    r112_total = tl.sum(r112_weights, axis=1)
    r112_maximum = tl.max(r112_row_values, axis=1)
    r112_value = tl.exp(tl.load($(port_candidate_vmasked_fill_2) + ((((r112_z / $(256)) % $(8)) * $(256)) + (((r112_z / $(16)) % $(16)) * $(16)) + (r112_z % $(16))), dtype=tl.float32) - r112_maximum) / r112_total
    r112_value = r112_value.to(tl.float32)
    r112_value = tl.broadcast_to(r112_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_2) + r112_z, r112_value)
  }

private theorem exact_source (reuse : Bool) : (code 2048 reuse).surfaceBody = slice (body reuse) 592 11 := by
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
    (in0 : 2048 ≤ limits reuse (port_candidate_vmasked_fill_2 reuse)) (out : n ≤ limits reuse (port_candidate_vsoftmax_2 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 592 11) s t := by
  let t := evaluate M 2048 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At592

namespace At603

private def port_candidate_vsoftmax_2 (reuse : Bool) : RegionName := "candidate_vsoftmax_2"
private def port_candidate_vto_copy_43 (reuse : Bool) : RegionName := "candidate_vto_copy_43"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_2 := port_candidate_vsoftmax_2 reuse
  let port_candidate_vto_copy_43 := port_candidate_vto_copy_43 reuse
  triton {
    r113_z = tl.arange($(n))
    r113_value = tl.load($(port_candidate_vsoftmax_2) + ((((r113_z / $(256)) % $(8)) * $(256)) + (((r113_z / $(16)) % $(16)) * $(16)) + (r113_z % $(16))), dtype=tl.float32)
    r113_value = r113_value.to(tl.bfloat16)
    r113_value = tl.broadcast_to(r113_value, [$(n)])
    tl.store($(port_candidate_vto_copy_43) + r113_z, r113_value)
  }

private theorem exact_source (reuse : Bool) : (code 2048 reuse).surfaceBody = slice (body reuse) 603 5 := by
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
    (in0 : 2048 ≤ limits reuse (port_candidate_vsoftmax_2 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_43 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 603 5) s t := by
  let t := evaluate M 2048 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At603

namespace At616

private def port_candidate_vmm_4 (reuse : Bool) : RegionName := "candidate_vmm_4"
private def port_candidate_vmm_6 (reuse : Bool) : RegionName := "candidate_vmm_6"
private def port_candidate_vmm_8 (reuse : Bool) : RegionName := "candidate_vmm_8"
private def port_candidate_vcat_6 (reuse : Bool) : RegionName := "candidate_vcat_6"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_4 := port_candidate_vmm_4 reuse
  let port_candidate_vmm_6 := port_candidate_vmm_6 reuse
  let port_candidate_vmm_8 := port_candidate_vmm_8 reuse
  let port_candidate_vcat_6 := port_candidate_vcat_6 reuse
  triton {
    r115_z = tl.arange($(n))
    r115_value = tl.where(((r115_z / $(4096)) % $(32)) < $(12), tl.load($(port_candidate_vmm_4) + (((((((r115_z / $(512)) % $(8)) * $(12)) + (((r115_z / $(4096)) % $(32)) - $(0))) % $(96)) * $(512)) + (r115_z % $(512))), dtype=tl.bfloat16), tl.where(((r115_z / $(4096)) % $(32)) < $(16), tl.load($(port_candidate_vmm_6) + (((((((r115_z / $(512)) % $(8)) * $(4)) + (((r115_z / $(4096)) % $(32)) - $(12))) % $(32)) * $(512)) + (r115_z % $(512))), dtype=tl.bfloat16), tl.load($(port_candidate_vmm_8) + (((((((r115_z / $(512)) % $(8)) * $(16)) + (((r115_z / $(4096)) % $(32)) - $(16))) % $(128)) * $(512)) + (r115_z % $(512))), dtype=tl.bfloat16)))
    r115_value = r115_value.to(tl.bfloat16)
    r115_value = tl.broadcast_to(r115_value, [$(n)])
    tl.store($(port_candidate_vcat_6) + r115_z, r115_value)
  }

private theorem exact_source (reuse : Bool) : (code 131072 reuse).surfaceBody = slice (body reuse) 616 5 := by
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
    (in0 : 49152 ≤ limits reuse (port_candidate_vmm_4 reuse)) (in1 : 16384 ≤ limits reuse (port_candidate_vmm_6 reuse)) (in2 : 65536 ≤ limits reuse (port_candidate_vmm_8 reuse)) (out : n ≤ limits reuse (port_candidate_vcat_6 reuse)) :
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
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 616 5) s
      (evaluate M 131072 reuse s).val := by
  let t := evaluate M 131072 reuse s
  exact pin ⟨t.property, safe M 131072 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 616 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

theorem first_mem (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (g : Fin 8) (i : Fin 512) (fits : 4096 ≤ n) :
    (evaluate M n reuse s).val.mem "candidate_vcat_6" (g.val * 512 + i.val) =
      Cell.mk .bf16 ((model M).cast none .bf16 .bf16
        ((s.mem "candidate_vmm_4" (g.val * 6144 + i.val)).read .bf16)) := by
  let addr := g.val * 512 + i.val
  have boundG := g.isLt
  have boundI := i.isLt
  have inside : addr < n := by dsimp [addr]; omega
  have row : addr / 4096 % 32 = 0 := by dsimp [addr]; omega
  have head : addr / 512 % 8 = g.val := by dsimp [addr]; omega
  have lane : addr % 512 = i.val := by dsimp [addr]; omega
  have enough : g.val * 12 < 96 := by omega
  change (evaluate M n reuse s).val.mem (port_candidate_vcat_6 reuse) addr = _
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at n (port_candidate_vcat_6 reuse) _ _ addr inside]
  simp only [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex,
    integralMod, integralFloorDiv, ofFloat, toFloat, row, head, lane, Nat.zero_sub,
    Nat.add_zero, Nat.mod_eq_of_lt enough, port_candidate_vmm_4, Nat.mul_assoc]
  rfl

#axiomsClean first_mem

end At616

namespace At629

private def port_candidate_vadd_6 (reuse : Bool) : RegionName := "candidate_vadd_6"
private def port_candidate_vto_copy_44 (reuse : Bool) : RegionName := "candidate_vto_copy_44"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vadd_6 := port_candidate_vadd_6 reuse
  let port_candidate_vto_copy_44 := port_candidate_vto_copy_44 reuse
  triton {
    r118_z = tl.arange($(n))
    r118_value = tl.load($(port_candidate_vadd_6) + ((((r118_z / $(64)) % $(12)) * $(512)) + (((r118_z / $(768)) % $(8)) * $(64)) + (r118_z % $(64)) + $(16384)), dtype=tl.bfloat16)
    r118_value = r118_value.to(tl.float32)
    r118_value = tl.broadcast_to(r118_value, [$(n)])
    tl.store($(port_candidate_vto_copy_44) + r118_z, r118_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 629 5 := by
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
    (in0 : 65536 ≤ limits reuse (port_candidate_vadd_6 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_44 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 629 5) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At629

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice583
