import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1389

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


namespace At1389

private def port_candidate_vsoftmax_11 (reuse : Bool) : RegionName := "candidate_vsoftmax_11"
private def port_candidate_vto_copy_88 (reuse : Bool) : RegionName := "candidate_vto_copy_88"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vsoftmax_11 := port_candidate_vsoftmax_11 reuse
  let port_candidate_vto_copy_88 := port_candidate_vto_copy_88 reuse
  triton {
    r257_z = tl.arange($(n))
    r257_value = tl.load($(port_candidate_vsoftmax_11) + ((((r257_z / $(768)) % $(8)) * $(768)) + (((r257_z / $(48)) % $(16)) * $(48)) + (r257_z % $(48))), dtype=tl.float32)
    r257_value = r257_value.to(tl.bfloat16)
    r257_value = tl.broadcast_to(r257_value, [$(n)])
    tl.store($(port_candidate_vto_copy_88) + r257_z, r257_value)
  }

private theorem exact_source (reuse : Bool) : (code 6144 reuse).surfaceBody = slice (body reuse) 1389 5 := by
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
    (in0 : 6144 ≤ limits reuse (port_candidate_vsoftmax_11 reuse)) (out : n ≤ limits reuse (port_candidate_vto_copy_88 reuse)) :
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
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1389 5) s t := by
  let t := evaluate M 6144 reuse s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)⟩

#axiomsClean execute

end At1389

namespace At1402

private def port_candidate_vmm_22 (reuse : Bool) : RegionName := "candidate_vmm_22"
private def port_candidate_vmm_24 (reuse : Bool) : RegionName := "candidate_vmm_24"
private def port_candidate_vmm_26 (reuse : Bool) : RegionName := "candidate_vmm_26"
private def port_candidate_vcat_9 (reuse : Bool) : RegionName := if reuse then "candidate_vcat_12" else "candidate_vcat_9"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vmm_22 := port_candidate_vmm_22 reuse
  let port_candidate_vmm_24 := port_candidate_vmm_24 reuse
  let port_candidate_vmm_26 := port_candidate_vmm_26 reuse
  let port_candidate_vcat_9 := port_candidate_vcat_9 reuse
  triton {
    r259_z = tl.arange($(n))
    r259_value = tl.where(((r259_z / $(4096)) % $(32)) < $(12), tl.load($(port_candidate_vmm_22) + (((((((r259_z / $(512)) % $(8)) * $(12)) + (((r259_z / $(4096)) % $(32)) - $(0))) % $(96)) * $(512)) + (r259_z % $(512))), dtype=tl.bfloat16), tl.where(((r259_z / $(4096)) % $(32)) < $(16), tl.load($(port_candidate_vmm_24) + (((((((r259_z / $(512)) % $(8)) * $(4)) + (((r259_z / $(4096)) % $(32)) - $(12))) % $(32)) * $(512)) + (r259_z % $(512))), dtype=tl.bfloat16), tl.load($(port_candidate_vmm_26) + (((((((r259_z / $(512)) % $(8)) * $(16)) + (((r259_z / $(4096)) % $(32)) - $(16))) % $(128)) * $(512)) + (r259_z % $(512))), dtype=tl.bfloat16)))
    r259_value = r259_value.to(tl.bfloat16)
    r259_value = tl.broadcast_to(r259_value, [$(n)])
    tl.store($(port_candidate_vcat_9) + r259_z, r259_value)
  }

private theorem exact_source (reuse : Bool) : (code 131072 reuse).surfaceBody = slice (body reuse) 1402 5 := by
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
    (in0 : 49152 ≤ limits reuse (port_candidate_vmm_22 reuse)) (in1 : 16384 ≤ limits reuse (port_candidate_vmm_24 reuse)) (in2 : 65536 ≤ limits reuse (port_candidate_vmm_26 reuse)) (out : n ≤ limits reuse (port_candidate_vcat_9 reuse)) :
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
    Trace (model M) (limits reuse) (slice (body reuse) 1402 5) s
      (evaluate M 131072 reuse s).val := by
  let t := evaluate M 131072 reuse s
  exact pin ⟨t.property, safe M 131072 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1402 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At1402

namespace At1411

private def port_candidate_vbmm_6 (reuse : Bool) : RegionName := "candidate_vbmm_6"
private def port_candidate_vbmm_11 (reuse : Bool) : RegionName := "candidate_vbmm_11"
private def port_candidate_vbmm_16 (reuse : Bool) : RegionName := "candidate_vbmm_16"
private def port_candidate_vbmm_21 (reuse : Bool) : RegionName := "candidate_vbmm_21"
private def port_candidate_vcat_10 (reuse : Bool) : RegionName := if reuse then "candidate_vcat_14" else "candidate_vcat_10"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vbmm_6 := port_candidate_vbmm_6 reuse
  let port_candidate_vbmm_11 := port_candidate_vbmm_11 reuse
  let port_candidate_vbmm_16 := port_candidate_vbmm_16 reuse
  let port_candidate_vbmm_21 := port_candidate_vbmm_21 reuse
  let port_candidate_vcat_10 := port_candidate_vcat_10 reuse
  triton {
    r261_z = tl.arange($(n))
    r261_value = tl.where(((r261_z / $(1024)) % $(128)) < $(32), tl.load($(port_candidate_vbmm_6) + ((((r261_z / $(128)) % $(8)) * $(4096)) + (((((r261_z / $(1024)) % $(128)) - $(0)) % $(32)) * $(128)) + (r261_z % $(128))), dtype=tl.bfloat16), tl.where(((r261_z / $(1024)) % $(128)) < $(64), tl.load($(port_candidate_vbmm_11) + ((((r261_z / $(128)) % $(8)) * $(4096)) + (((((r261_z / $(1024)) % $(128)) - $(32)) % $(32)) * $(128)) + (r261_z % $(128))), dtype=tl.bfloat16), tl.where(((r261_z / $(1024)) % $(128)) < $(96), tl.load($(port_candidate_vbmm_16) + ((((r261_z / $(128)) % $(8)) * $(4096)) + (((((r261_z / $(1024)) % $(128)) - $(64)) % $(32)) * $(128)) + (r261_z % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vbmm_21) + ((((r261_z / $(128)) % $(8)) * $(4096)) + (((((r261_z / $(1024)) % $(128)) - $(96)) % $(32)) * $(128)) + (r261_z % $(128))), dtype=tl.bfloat16))))
    r261_value = r261_value.to(tl.bfloat16)
    r261_value = tl.broadcast_to(r261_value, [$(n)])
    tl.store($(port_candidate_vcat_10) + r261_z, r261_value)
  }

private theorem exact_source (reuse : Bool) : (code 131072 reuse).surfaceBody = slice (body reuse) 1411 5 := by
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
    (in0 : 32768 ≤ limits reuse (port_candidate_vbmm_6 reuse)) (in1 : 32768 ≤ limits reuse (port_candidate_vbmm_11 reuse)) (in2 : 32768 ≤ limits reuse (port_candidate_vbmm_16 reuse)) (in3 : 32768 ≤ limits reuse (port_candidate_vbmm_21 reuse)) (out : n ≤ limits reuse (port_candidate_vcat_10 reuse)) :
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
    | refine Nat.lt_of_lt_of_le ?_ in3
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem evaluate_trace (M : Algebra Word) (reuse : Bool) (s : State Word) :
    Trace (model M) (limits reuse) (slice (body reuse) 1411 5) s
      (evaluate M 131072 reuse s).val := by
  let t := evaluate M 131072 reuse s
  exact pin ⟨t.property, safe M 131072 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1411 5) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

def joinedRegion (reuse : Bool) : RegionName := port_candidate_vcat_10 reuse

set_option maxRecDepth 2500 in
set_option maxHeartbeats 4500000 in
theorem first_mem (M : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (i : Fin 1024) (fits : 1024 ≤ n) :
    (evaluate M n reuse s).val.mem (joinedRegion reuse) i.val =
      Cell.mk .bf16 ((model M).cast none .bf16 .bf16
        ((s.mem "candidate_vbmm_6" (i.val / 128 % 8 * 4096 + i.val % 128)).read .bf16)) := by
  have inside := i.isLt
  have row : i.val / 1024 % 128 = 0 := by omega
  have shortRow : i.val / 1024 % 32 = 0 := by omega
  unfold joinedRegion
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at n (port_candidate_vcat_10 reuse) _ _ i.val (inside.trans_le fits)]
  simp only [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
    integralFloorDiv, ofFloat, toFloat, row, shortRow, Nat.zero_sub, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
    port_candidate_vbmm_6, if_pos (by decide : (0 : Nat) < 32)]

#axiomsClean first_mem

end At1411

namespace At1429

private def port_candidate_vindex_3 (reuse : Bool) : RegionName := "candidate_vindex_3"
private def port_out (reuse : Bool) : RegionName := "out"

private def code (n : Nat) (reuse : Bool) : ComputeKernel :=
  let port_candidate_vindex_3 := port_candidate_vindex_3 reuse
  let port_out := port_out reuse
  triton {
    z = tl.arange($(n))
    value = tl.load($(port_candidate_vindex_3) + ((((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(port_out) + z, value)
  }

private theorem exact_source (reuse : Bool) : (code 65536 reuse).surfaceBody = slice (body reuse) 1429 4 := by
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
    (in0 : 65536 ≤ limits reuse (port_candidate_vindex_3 reuse)) (out : n ≤ limits reuse (port_out reuse)) :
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
    Trace (model M) (limits reuse) (slice (body reuse) 1429 4) s
      (evaluate M 65536 reuse s).val := by
  let t := evaluate M 65536 reuse s
  exact pin ⟨t.property, safe M 65536 reuse s (by decide) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩ (exact_source reuse)

theorem execute (M : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (model M) (limits reuse) (slice (body reuse) 1429 4) s t :=
  ⟨_, evaluate_trace M reuse s⟩

#axiomsClean execute

end At1429

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Pointwise.Slice1389
