import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice655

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


namespace At655

private def port_candidate_vsub_13  : RegionName := "candidate_vsub_13"
private def port_candidate_vgt_4  : RegionName := "candidate_vgt_4"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_13 := port_candidate_vsub_13
  let port_candidate_vgt_4 := port_candidate_vgt_4
  triton {
    r128_z = tl.arange($(n))
    r128_value = (tl.cast((r128_z % $(16)), tl.int64) > tl.load($(port_candidate_vsub_13) + ((r128_z / $(16)) % $(4)), dtype=tl.int64))
    r128_value = tl.broadcast_to(r128_value, [$(n)])
    tl.store($(port_candidate_vgt_4) + r128_z, r128_value)
  }

private theorem exact_source  : (code 64).surfaceBody = slice body 655 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 64)
    (in0 : 4 ≤ limits (port_candidate_vsub_13)) (out : n ≤ limits (port_candidate_vgt_4)) :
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
    ∃ t, Trace (model M) limits (slice body 655 4) s t := by
  let t := evaluate M 64 s
  exact ⟨t.val, pin ⟨t.property, safe M 64 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At655

namespace At659

private def port_candidate_vgt_4  : RegionName := "candidate_vgt_4"
private def port_candidate_vmul_27  : RegionName := "candidate_vmul_27"
private def port_candidate_vmasked_fill_4  : RegionName := "candidate_vmasked_fill_4"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_4 := port_candidate_vgt_4
  let port_candidate_vmul_27 := port_candidate_vmul_27
  let port_candidate_vmasked_fill_4 := port_candidate_vmasked_fill_4
  triton {
    r129_z = tl.arange($(n))
    r129_value = tl.where(tl.load($(port_candidate_vgt_4) + ((((r129_z / $(16)) % $(4)) * $(16)) + (r129_z % $(16))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_27) + ((((r129_z / $(64)) % $(8)) * $(64)) + (((r129_z / $(16)) % $(4)) * $(16)) + (r129_z % $(16))), dtype=tl.float32))
    r129_value = r129_value.to(tl.float32)
    r129_value = tl.broadcast_to(r129_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_4) + r129_z, r129_value)
  }

private theorem exact_source  : (code 512).surfaceBody = slice body 659 5 := by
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
    (in0 : 64 ≤ limits (port_candidate_vgt_4)) (in1 : 512 ≤ limits (port_candidate_vmul_27)) (out : n ≤ limits (port_candidate_vmasked_fill_4)) :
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
    ∃ t, Trace (model M) limits (slice body 659 5) s t := by
  let t := evaluate M 512 s
  exact ⟨t.val, pin ⟨t.property, safe M 512 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At659

namespace At664

private def port_candidate_vmasked_fill_4  : RegionName := "candidate_vmasked_fill_4"
private def port_candidate_vsoftmax_4  : RegionName := "candidate_vsoftmax_4"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_4 := port_candidate_vmasked_fill_4
  let port_candidate_vsoftmax_4 := port_candidate_vsoftmax_4
  triton {
    r130_z = tl.arange($(n))
    r130_lane = tl.arange($(16))
    r130_row_values = tl.load($(port_candidate_vmasked_fill_4) + ((((r130_z[:, None] / $(64)) % $(8)) * $(64)) + (((r130_z[:, None] / $(16)) % $(4)) * $(16)) + (r130_lane[None, :] % $(16))), dtype=tl.float32)
    r130_maximum = tl.max(r130_row_values, axis=1, keep_dims=true)
    r130_weights = tl.exp(r130_row_values - r130_maximum)
    r130_total = tl.sum(r130_weights, axis=1)
    r130_maximum = tl.max(r130_row_values, axis=1)
    r130_value = tl.exp(tl.load($(port_candidate_vmasked_fill_4) + ((((r130_z / $(64)) % $(8)) * $(64)) + (((r130_z / $(16)) % $(4)) * $(16)) + (r130_z % $(16))), dtype=tl.float32) - r130_maximum) / r130_total
    r130_value = r130_value.to(tl.float32)
    r130_value = tl.broadcast_to(r130_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_4) + r130_z, r130_value)
  }

private theorem exact_source  : (code 512).surfaceBody = slice body 664 11 := by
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
    (in0 : 512 ≤ limits (port_candidate_vmasked_fill_4)) (out : n ≤ limits (port_candidate_vsoftmax_4)) :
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
    ∃ t, Trace (model M) limits (slice body 664 11) s t := by
  let t := evaluate M 512 s
  exact ⟨t.val, pin ⟨t.property, safe M 512 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At664

namespace At675

private def port_candidate_vsoftmax_4  : RegionName := "candidate_vsoftmax_4"
private def port_candidate_vto_copy_43  : RegionName := "candidate_vto_copy_43"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsoftmax_4 := port_candidate_vsoftmax_4
  let port_candidate_vto_copy_43 := port_candidate_vto_copy_43
  triton {
    r131_z = tl.arange($(n))
    r131_value = tl.load($(port_candidate_vsoftmax_4) + ((((r131_z / $(64)) % $(8)) * $(64)) + (((r131_z / $(16)) % $(4)) * $(16)) + (r131_z % $(16))), dtype=tl.float32)
    r131_value = r131_value.to(tl.bfloat16)
    r131_value = tl.broadcast_to(r131_value, [$(n)])
    tl.store($(port_candidate_vto_copy_43) + r131_z, r131_value)
  }

private theorem exact_source  : (code 512).surfaceBody = slice body 675 5 := by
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
    (in0 : 512 ≤ limits (port_candidate_vsoftmax_4)) (out : n ≤ limits (port_candidate_vto_copy_43)) :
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
    ∃ t, Trace (model M) limits (slice body 675 5) s t := by
  let t := evaluate M 512 s
  exact ⟨t.val, pin ⟨t.property, safe M 512 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At675

namespace At684

private def port_candidate_vcat_9  : RegionName := "candidate_vcat_9"
private def port_candidate_vto_copy_44  : RegionName := "candidate_vto_copy_44"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_9 := port_candidate_vcat_9
  let port_candidate_vto_copy_44 := port_candidate_vto_copy_44
  triton {
    r133_z = tl.arange($(n))
    r133_value = tl.load($(port_candidate_vcat_9) + ((((r133_z / $(192)) % $(16)) * $(1536)) + (((r133_z / $(3072)) % $(8)) * $(192)) + (r133_z % $(192)) + $(24576)), dtype=tl.bfloat16)
    r133_value = r133_value.to(tl.float32)
    r133_value = tl.broadcast_to(r133_value, [$(n)])
    tl.store($(port_candidate_vto_copy_44) + r133_z, r133_value)
  }

private theorem exact_source  : (code 24576).surfaceBody = slice body 684 5 := by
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
    (in0 : 49152 ≤ limits (port_candidate_vcat_9)) (out : n ≤ limits (port_candidate_vto_copy_44)) :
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
    ∃ t, Trace (model M) limits (slice body 684 5) s t := by
  let t := evaluate M 24576 s
  exact ⟨t.val, pin ⟨t.property, safe M 24576 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At684

namespace At689

private def port_candidate_vcat_10  : RegionName := "candidate_vcat_10"
private def port_candidate_vto_copy_45  : RegionName := "candidate_vto_copy_45"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_10 := port_candidate_vcat_10
  let port_candidate_vto_copy_45 := port_candidate_vto_copy_45
  triton {
    r134_z = tl.arange($(n))
    r134_value = tl.load($(port_candidate_vcat_10) + ((((r134_z / $(192)) % $(64)) * $(1536)) + (((r134_z / $(12288)) % $(8)) * $(192)) + (r134_z % $(192)) + $(98304)), dtype=tl.bfloat16)
    r134_value = r134_value.to(tl.float32)
    r134_value = tl.broadcast_to(r134_value, [$(n)])
    tl.store($(port_candidate_vto_copy_45) + r134_z, r134_value)
  }

private theorem exact_source  : (code 98304).surfaceBody = slice body 689 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 98304)
    (in0 : 196608 ≤ limits (port_candidate_vcat_10)) (out : n ≤ limits (port_candidate_vto_copy_45)) :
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
    ∃ t, Trace (model M) limits (slice body 689 5) s t := by
  let t := evaluate M 98304 s
  exact ⟨t.val, pin ⟨t.property, safe M 98304 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At689

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice655
