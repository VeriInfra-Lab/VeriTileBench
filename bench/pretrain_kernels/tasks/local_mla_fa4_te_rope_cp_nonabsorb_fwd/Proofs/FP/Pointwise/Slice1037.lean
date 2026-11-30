import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice1037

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


namespace At1037

private def port_candidate_vsub_19  : RegionName := "candidate_vsub_19"
private def port_candidate_vgt_10  : RegionName := "candidate_vgt_10"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_19 := port_candidate_vsub_19
  let port_candidate_vgt_10 := port_candidate_vgt_10
  triton {
    r204_z = tl.arange($(n))
    r204_value = (tl.cast((r204_z % $(12)), tl.int64) > tl.load($(port_candidate_vsub_19) + ((r204_z / $(12)) % $(4)), dtype=tl.int64))
    r204_value = tl.broadcast_to(r204_value, [$(n)])
    tl.store($(port_candidate_vgt_10) + r204_z, r204_value)
  }

private theorem exact_source  : (code 48).surfaceBody = slice body 1037 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 48)
    (in0 : 4 ≤ limits (port_candidate_vsub_19)) (out : n ≤ limits (port_candidate_vgt_10)) :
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
    ∃ t, Trace (model M) limits (slice body 1037 4) s t := by
  let t := evaluate M 48 s
  exact ⟨t.val, pin ⟨t.property, safe M 48 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1037

namespace At1041

private def port_candidate_vgt_10  : RegionName := "candidate_vgt_10"
private def port_candidate_vmul_33  : RegionName := "candidate_vmul_33"
private def port_candidate_vmasked_fill_10  : RegionName := "candidate_vmasked_fill_10"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_10 := port_candidate_vgt_10
  let port_candidate_vmul_33 := port_candidate_vmul_33
  let port_candidate_vmasked_fill_10 := port_candidate_vmasked_fill_10
  triton {
    r205_z = tl.arange($(n))
    r205_value = tl.where(tl.load($(port_candidate_vgt_10) + ((((r205_z / $(12)) % $(4)) * $(12)) + (r205_z % $(12))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_33) + ((((r205_z / $(48)) % $(8)) * $(48)) + (((r205_z / $(12)) % $(4)) * $(12)) + (r205_z % $(12))), dtype=tl.float32))
    r205_value = r205_value.to(tl.float32)
    r205_value = tl.broadcast_to(r205_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_10) + r205_z, r205_value)
  }

private theorem exact_source  : (code 384).surfaceBody = slice body 1041 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 384)
    (in0 : 48 ≤ limits (port_candidate_vgt_10)) (in1 : 384 ≤ limits (port_candidate_vmul_33)) (out : n ≤ limits (port_candidate_vmasked_fill_10)) :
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
    ∃ t, Trace (model M) limits (slice body 1041 5) s t := by
  let t := evaluate M 384 s
  exact ⟨t.val, pin ⟨t.property, safe M 384 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1041

namespace At1046

private def port_candidate_vmasked_fill_10  : RegionName := "candidate_vmasked_fill_10"
private def port_candidate_vsoftmax_10  : RegionName := "candidate_vsoftmax_10"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_10 := port_candidate_vmasked_fill_10
  let port_candidate_vsoftmax_10 := port_candidate_vsoftmax_10
  triton {
    r206_z = tl.arange($(n))
    r206_lane = tl.arange($(12))
    r206_row_values = tl.load($(port_candidate_vmasked_fill_10) + ((((r206_z[:, None] / $(48)) % $(8)) * $(48)) + (((r206_z[:, None] / $(12)) % $(4)) * $(12)) + (r206_lane[None, :] % $(12))), dtype=tl.float32)
    r206_maximum = tl.max(r206_row_values, axis=1, keep_dims=true)
    r206_weights = tl.exp(r206_row_values - r206_maximum)
    r206_total = tl.sum(r206_weights, axis=1)
    r206_maximum = tl.max(r206_row_values, axis=1)
    r206_value = tl.exp(tl.load($(port_candidate_vmasked_fill_10) + ((((r206_z / $(48)) % $(8)) * $(48)) + (((r206_z / $(12)) % $(4)) * $(12)) + (r206_z % $(12))), dtype=tl.float32) - r206_maximum) / r206_total
    r206_value = r206_value.to(tl.float32)
    r206_value = tl.broadcast_to(r206_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_10) + r206_z, r206_value)
  }

private theorem exact_source  : (code 384).surfaceBody = slice body 1046 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 384)
    (in0 : 384 ≤ limits (port_candidate_vmasked_fill_10)) (out : n ≤ limits (port_candidate_vsoftmax_10)) :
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
    ∃ t, Trace (model M) limits (slice body 1046 11) s t := by
  let t := evaluate M 384 s
  exact ⟨t.val, pin ⟨t.property, safe M 384 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1046

namespace At1057

private def port_candidate_vsoftmax_10  : RegionName := "candidate_vsoftmax_10"
private def port_candidate_vto_copy_61  : RegionName := "candidate_vto_copy_61"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsoftmax_10 := port_candidate_vsoftmax_10
  let port_candidate_vto_copy_61 := port_candidate_vto_copy_61
  triton {
    r207_z = tl.arange($(n))
    r207_value = tl.load($(port_candidate_vsoftmax_10) + ((((r207_z / $(48)) % $(8)) * $(48)) + (((r207_z / $(12)) % $(4)) * $(12)) + (r207_z % $(12))), dtype=tl.float32)
    r207_value = r207_value.to(tl.bfloat16)
    r207_value = tl.broadcast_to(r207_value, [$(n)])
    tl.store($(port_candidate_vto_copy_61) + r207_z, r207_value)
  }

private theorem exact_source  : (code 384).surfaceBody = slice body 1057 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 384)
    (in0 : 384 ≤ limits (port_candidate_vsoftmax_10)) (out : n ≤ limits (port_candidate_vto_copy_61)) :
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
    ∃ t, Trace (model M) limits (slice body 1057 5) s t := by
  let t := evaluate M 384 s
  exact ⟨t.val, pin ⟨t.property, safe M 384 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1057

namespace At1066

private def port_candidate_vcat_15  : RegionName := "candidate_vcat_15"
private def port_candidate_vto_copy_62  : RegionName := "candidate_vto_copy_62"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_15 := port_candidate_vcat_15
  let port_candidate_vto_copy_62 := port_candidate_vto_copy_62
  triton {
    r209_z = tl.arange($(n))
    r209_value = tl.load($(port_candidate_vcat_15) + ((((r209_z / $(192)) % $(16)) * $(1536)) + (((r209_z / $(3072)) % $(8)) * $(192)) + (r209_z % $(192)) + $(24576)), dtype=tl.bfloat16)
    r209_value = r209_value.to(tl.float32)
    r209_value = tl.broadcast_to(r209_value, [$(n)])
    tl.store($(port_candidate_vto_copy_62) + r209_z, r209_value)
  }

private theorem exact_source  : (code 24576).surfaceBody = slice body 1066 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 24576)
    (in0 : 49152 ≤ limits (port_candidate_vcat_15)) (out : n ≤ limits (port_candidate_vto_copy_62)) :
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
    ∃ t, Trace (model M) limits (slice body 1066 5) s t := by
  let t := evaluate M 24576 s
  exact ⟨t.val, pin ⟨t.property, safe M 24576 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1066

namespace At1071

private def port_candidate_vcat_16  : RegionName := "candidate_vcat_16"
private def port_candidate_vto_copy_63  : RegionName := "candidate_vto_copy_63"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_16 := port_candidate_vcat_16
  let port_candidate_vto_copy_63 := port_candidate_vto_copy_63
  triton {
    r210_z = tl.arange($(n))
    r210_value = tl.load($(port_candidate_vcat_16) + ((((r210_z / $(192)) % $(48)) * $(1536)) + (((r210_z / $(9216)) % $(8)) * $(192)) + (r210_z % $(192)) + $(98304)), dtype=tl.bfloat16)
    r210_value = r210_value.to(tl.float32)
    r210_value = tl.broadcast_to(r210_value, [$(n)])
    tl.store($(port_candidate_vto_copy_63) + r210_z, r210_value)
  }

private theorem exact_source  : (code 73728).surfaceBody = slice body 1071 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 73728)
    (in0 : 196608 ≤ limits (port_candidate_vcat_16)) (out : n ≤ limits (port_candidate_vto_copy_63)) :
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
    ∃ t, Trace (model M) limits (slice body 1071 5) s t := by
  let t := evaluate M 73728 s
  exact ⟨t.val, pin ⟨t.property, safe M 73728 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At1071

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice1037
