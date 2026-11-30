import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice1113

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


namespace At1113

private def port_candidate_vsoftmax_11  : RegionName := "candidate_vsoftmax_11"
private def port_candidate_vto_copy_64  : RegionName := "candidate_vto_copy_64"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsoftmax_11 := port_candidate_vsoftmax_11
  let port_candidate_vto_copy_64 := port_candidate_vto_copy_64
  triton {
    r218_z = tl.arange($(n))
    r218_value = tl.load($(port_candidate_vsoftmax_11) + ((((r218_z / $(768)) % $(8)) * $(768)) + (((r218_z / $(48)) % $(16)) * $(48)) + (r218_z % $(48))), dtype=tl.float32)
    r218_value = r218_value.to(tl.bfloat16)
    r218_value = tl.broadcast_to(r218_value, [$(n)])
    tl.store($(port_candidate_vto_copy_64) + r218_z, r218_value)
  }

private theorem exact_source  : (code 6144).surfaceBody = slice body 1113 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 6144)
    (in0 : 6144 ≤ limits (port_candidate_vsoftmax_11)) (out : n ≤ limits (port_candidate_vto_copy_64)) :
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
    ∃ t, Trace (model M) limits (slice body 1113 5) s t := by
  let t := evaluate M 6144 s
  exact ⟨t.val, pin ⟨t.property, safe M 6144 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1113

namespace At1122

private def port_candidate_vbmm_29  : RegionName := "candidate_vbmm_29"
private def port_candidate_vbmm_31  : RegionName := "candidate_vbmm_31"
private def port_candidate_vbmm_33  : RegionName := "candidate_vbmm_33"
private def port_candidate_vcat_17  : RegionName := "candidate_vcat_17"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_29 := port_candidate_vbmm_29
  let port_candidate_vbmm_31 := port_candidate_vbmm_31
  let port_candidate_vbmm_33 := port_candidate_vbmm_33
  let port_candidate_vcat_17 := port_candidate_vcat_17
  triton {
    r220_z = tl.arange($(n))
    r220_value = tl.where(((r220_z / $(1024)) % $(32)) < $(12), tl.load($(port_candidate_vbmm_29) + ((((((((r220_z / $(128)) % $(8)) * $(1536)) + ((((r220_z / $(1024)) % $(32)) - $(0)) * $(128)) + (r220_z % $(128))) / $(1536)) % $(8)) * $(1536)) + ((((((r220_z / $(128)) % $(8)) * $(12)) + (((r220_z / $(1024)) % $(32)) - $(0))) % $(12)) * $(128)) + (r220_z % $(128))), dtype=tl.bfloat16), tl.where(((r220_z / $(1024)) % $(32)) < $(16), tl.load($(port_candidate_vbmm_31) + ((((((((r220_z / $(128)) % $(8)) * $(512)) + ((((r220_z / $(1024)) % $(32)) - $(12)) * $(128)) + (r220_z % $(128))) / $(512)) % $(8)) * $(512)) + ((((((r220_z / $(128)) % $(8)) * $(4)) + (((r220_z / $(1024)) % $(32)) - $(12))) % $(4)) * $(128)) + (r220_z % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vbmm_33) + ((((((((r220_z / $(128)) % $(8)) * $(2048)) + ((((r220_z / $(1024)) % $(32)) - $(16)) * $(128)) + (r220_z % $(128))) / $(2048)) % $(8)) * $(2048)) + ((((((r220_z / $(128)) % $(8)) * $(16)) + (((r220_z / $(1024)) % $(32)) - $(16))) % $(16)) * $(128)) + (r220_z % $(128))), dtype=tl.bfloat16)))
    r220_value = r220_value.to(tl.bfloat16)
    r220_value = tl.broadcast_to(r220_value, [$(n)])
    tl.store($(port_candidate_vcat_17) + r220_z, r220_value)
  }

private theorem exact_source  : (code 32768).surfaceBody = slice body 1122 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 32768)
    (in0 : 12288 ≤ limits (port_candidate_vbmm_29)) (in1 : 4096 ≤ limits (port_candidate_vbmm_31)) (in2 : 16384 ≤ limits (port_candidate_vbmm_33)) (out : n ≤ limits (port_candidate_vcat_17)) :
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
    | refine Nat.lt_of_lt_of_le ?_ in2
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 1122 5) s t := by
  let t := evaluate M 32768 s
  exact ⟨t.val, pin ⟨t.property, safe M 32768 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1122

namespace At1127

private def port_candidate_vcat_8  : RegionName := "candidate_vcat_8"
private def port_candidate_vcat_11  : RegionName := "candidate_vcat_11"
private def port_candidate_vcat_14  : RegionName := "candidate_vcat_14"
private def port_candidate_vcat_17  : RegionName := "candidate_vcat_17"
private def port_candidate_vcat_18  : RegionName := "candidate_vcat_18"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_8 := port_candidate_vcat_8
  let port_candidate_vcat_11 := port_candidate_vcat_11
  let port_candidate_vcat_14 := port_candidate_vcat_14
  let port_candidate_vcat_17 := port_candidate_vcat_17
  let port_candidate_vcat_18 := port_candidate_vcat_18
  triton {
    r221_z = tl.arange($(n))
    r221_value = tl.where(((r221_z / $(1024)) % $(128)) < $(32), tl.load($(port_candidate_vcat_8) + ((((((r221_z / $(1024)) % $(128)) - $(0)) % $(32)) * $(1024)) + (((r221_z / $(128)) % $(8)) * $(128)) + (r221_z % $(128))), dtype=tl.bfloat16), tl.where(((r221_z / $(1024)) % $(128)) < $(64), tl.load($(port_candidate_vcat_11) + ((((((r221_z / $(1024)) % $(128)) - $(32)) % $(32)) * $(1024)) + (((r221_z / $(128)) % $(8)) * $(128)) + (r221_z % $(128))), dtype=tl.bfloat16), tl.where(((r221_z / $(1024)) % $(128)) < $(96), tl.load($(port_candidate_vcat_14) + ((((((r221_z / $(1024)) % $(128)) - $(64)) % $(32)) * $(1024)) + (((r221_z / $(128)) % $(8)) * $(128)) + (r221_z % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vcat_17) + ((((((r221_z / $(1024)) % $(128)) - $(96)) % $(32)) * $(1024)) + (((r221_z / $(128)) % $(8)) * $(128)) + (r221_z % $(128))), dtype=tl.bfloat16))))
    r221_value = r221_value.to(tl.bfloat16)
    r221_value = tl.broadcast_to(r221_value, [$(n)])
    tl.store($(port_candidate_vcat_18) + r221_z, r221_value)
  }

private theorem exact_source  : (code 131072).surfaceBody = slice body 1127 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 131072)
    (in0 : 32768 ≤ limits (port_candidate_vcat_8)) (in1 : 32768 ≤ limits (port_candidate_vcat_11)) (in2 : 32768 ≤ limits (port_candidate_vcat_14)) (in3 : 32768 ≤ limits (port_candidate_vcat_17)) (out : n ≤ limits (port_candidate_vcat_18)) :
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
    | refine Nat.lt_of_lt_of_le ?_ in2
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in3
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 1127 5) s (evaluate M 131072 s).val := by
  let t := evaluate M 131072 s
  exact pin ⟨t.property, safe M 131072 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 1127 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

set_option maxRecDepth 2500 in
theorem first_mem (M : Algebra Word) (n : Nat) (s : State Word)
    (i : Fin 1024) (fits : 1024 ≤ n) :
    (evaluate M n s).val.mem "candidate_vcat_18" i.val =
      Cell.mk .bf16 ((model M).cast none .bf16 .bf16
        ((s.mem "candidate_vcat_8" i.val).read .bf16)) := by
  have hi := i.isLt
  have row : i.val / 1024 % 128 = 0 := by omega
  have littleRow : i.val / 1024 % 32 = 0 := by omega
  have addr : i.val / 128 % 8 * 128 + i.val % 128 = i.val := by omega
  change (evaluate M n s).val.mem port_candidate_vcat_18 i.val = _
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at n port_candidate_vcat_18 _ _ i.val (hi.trans_le fits)]
  simp only [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
    integralFloorDiv, ofFloat, toFloat, row, littleRow, Nat.zero_sub, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, addr,
    if_pos (by decide : (0 : Nat) < 32), port_candidate_vcat_8]

#axiomsClean first_mem

end At1127

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice1113
