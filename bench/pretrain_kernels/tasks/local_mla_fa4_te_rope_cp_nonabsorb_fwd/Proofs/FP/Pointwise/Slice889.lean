import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice889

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


namespace At889

private def port_candidate_vbmm_24  : RegionName := "candidate_vbmm_24"
private def port_candidate_vmul_31  : RegionName := "candidate_vmul_31"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_24 := port_candidate_vbmm_24
  let port_candidate_vmul_31 := port_candidate_vmul_31
  triton {
    r174_z = tl.arange($(n))
    r174_value = (tl.load($(port_candidate_vbmm_24) + ((((r174_z / $(512)) % $(8)) * $(512)) + (((r174_z / $(32)) % $(16)) * $(32)) + (r174_z % $(32))), dtype=tl.float32) * 0.07216878364870322)
    r174_value = r174_value.to(tl.float32)
    r174_value = tl.broadcast_to(r174_value, [$(n)])
    tl.store($(port_candidate_vmul_31) + r174_z, r174_value)
  }

private theorem exact_source  : (code 4096).surfaceBody = slice body 889 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 4096)
    (in0 : 4096 ≤ limits (port_candidate_vbmm_24)) (out : n ≤ limits (port_candidate_vmul_31)) :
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
    ∃ t, Trace (model M) limits (slice body 889 5) s t := by
  let t := evaluate M 4096 s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At889

namespace At894

private def port_candidate_vadd_16  : RegionName := "candidate_vadd_16"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_16 := port_candidate_vadd_16
  triton {
    r175_z = tl.arange($(n))
    r175_value = (tl.cast(r175_z, tl.int64) + tl.full([], $(32), dtype=tl.int64))
    r175_value = tl.broadcast_to(r175_value, [$(n)])
    tl.store($(port_candidate_vadd_16) + r175_z, r175_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 894 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 16)
     (out : n ≤ limits (port_candidate_vadd_16)) :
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

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 894 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At894

namespace At898

private def port_candidate_vadd_16  : RegionName := "candidate_vadd_16"
private def port_candidate_vsub_17  : RegionName := "candidate_vsub_17"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vadd_16 := port_candidate_vadd_16
  let port_candidate_vsub_17 := port_candidate_vsub_17
  triton {
    r176_z = tl.arange($(n))
    r176_value = (tl.load($(port_candidate_vadd_16) + r176_z, dtype=tl.int64) - tl.full([], $(16), dtype=tl.int64))
    r176_value = tl.broadcast_to(r176_value, [$(n)])
    tl.store($(port_candidate_vsub_17) + r176_z, r176_value)
  }

private theorem exact_source  : (code 16).surfaceBody = slice body 898 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 16)
    (in0 : 16 ≤ limits (port_candidate_vadd_16)) (out : n ≤ limits (port_candidate_vsub_17)) :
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
    ∃ t, Trace (model M) limits (slice body 898 4) s t := by
  let t := evaluate M 16 s
  exact ⟨t.val, pin ⟨t.property, safe M 16 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At898

namespace At902

private def port_candidate_vsub_17  : RegionName := "candidate_vsub_17"
private def port_candidate_vgt_8  : RegionName := "candidate_vgt_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_17 := port_candidate_vsub_17
  let port_candidate_vgt_8 := port_candidate_vgt_8
  triton {
    r177_z = tl.arange($(n))
    r177_value = (tl.cast((r177_z % $(32)), tl.int64) > tl.load($(port_candidate_vsub_17) + ((r177_z / $(32)) % $(16)), dtype=tl.int64))
    r177_value = tl.broadcast_to(r177_value, [$(n)])
    tl.store($(port_candidate_vgt_8) + r177_z, r177_value)
  }

private theorem exact_source  : (code 512).surfaceBody = slice body 902 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 512)
    (in0 : 16 ≤ limits (port_candidate_vsub_17)) (out : n ≤ limits (port_candidate_vgt_8)) :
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
    ∃ t, Trace (model M) limits (slice body 902 4) s t := by
  let t := evaluate M 512 s
  exact ⟨t.val, pin ⟨t.property, safe M 512 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At902

namespace At906

private def port_candidate_vgt_8  : RegionName := "candidate_vgt_8"
private def port_candidate_vmul_31  : RegionName := "candidate_vmul_31"
private def port_candidate_vmasked_fill_8  : RegionName := "candidate_vmasked_fill_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_8 := port_candidate_vgt_8
  let port_candidate_vmul_31 := port_candidate_vmul_31
  let port_candidate_vmasked_fill_8 := port_candidate_vmasked_fill_8
  triton {
    r178_z = tl.arange($(n))
    r178_value = tl.where(tl.load($(port_candidate_vgt_8) + ((((r178_z / $(32)) % $(16)) * $(32)) + (r178_z % $(32))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_31) + ((((r178_z / $(512)) % $(8)) * $(512)) + (((r178_z / $(32)) % $(16)) * $(32)) + (r178_z % $(32))), dtype=tl.float32))
    r178_value = r178_value.to(tl.float32)
    r178_value = tl.broadcast_to(r178_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_8) + r178_z, r178_value)
  }

private theorem exact_source  : (code 4096).surfaceBody = slice body 906 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 4096)
    (in0 : 512 ≤ limits (port_candidate_vgt_8)) (in1 : 4096 ≤ limits (port_candidate_vmul_31)) (out : n ≤ limits (port_candidate_vmasked_fill_8)) :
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
    ∃ t, Trace (model M) limits (slice body 906 5) s t := by
  let t := evaluate M 4096 s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At906

namespace At911

private def port_candidate_vmasked_fill_8  : RegionName := "candidate_vmasked_fill_8"
private def port_candidate_vsoftmax_8  : RegionName := "candidate_vsoftmax_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_8 := port_candidate_vmasked_fill_8
  let port_candidate_vsoftmax_8 := port_candidate_vsoftmax_8
  triton {
    r179_z = tl.arange($(n))
    r179_lane = tl.arange($(32))
    r179_row_values = tl.load($(port_candidate_vmasked_fill_8) + ((((r179_z[:, None] / $(512)) % $(8)) * $(512)) + (((r179_z[:, None] / $(32)) % $(16)) * $(32)) + (r179_lane[None, :] % $(32))), dtype=tl.float32)
    r179_maximum = tl.max(r179_row_values, axis=1, keep_dims=true)
    r179_weights = tl.exp(r179_row_values - r179_maximum)
    r179_total = tl.sum(r179_weights, axis=1)
    r179_maximum = tl.max(r179_row_values, axis=1)
    r179_value = tl.exp(tl.load($(port_candidate_vmasked_fill_8) + ((((r179_z / $(512)) % $(8)) * $(512)) + (((r179_z / $(32)) % $(16)) * $(32)) + (r179_z % $(32))), dtype=tl.float32) - r179_maximum) / r179_total
    r179_value = r179_value.to(tl.float32)
    r179_value = tl.broadcast_to(r179_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_8) + r179_z, r179_value)
  }

private theorem exact_source  : (code 4096).surfaceBody = slice body 911 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 4096)
    (in0 : 4096 ≤ limits (port_candidate_vmasked_fill_8)) (out : n ≤ limits (port_candidate_vsoftmax_8)) :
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
    ∃ t, Trace (model M) limits (slice body 911 11) s t := by
  let t := evaluate M 4096 s
  exact ⟨t.val, pin ⟨t.property, safe M 4096 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At911

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice889
