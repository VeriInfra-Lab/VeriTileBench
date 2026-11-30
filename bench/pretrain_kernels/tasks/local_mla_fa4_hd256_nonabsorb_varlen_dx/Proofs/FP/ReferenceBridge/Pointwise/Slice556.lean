import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceBridge.Pointwise.Slice556

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.original.surfaceBody
noncomputable abbrev limits := WitnessInput.bounds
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


namespace At556

private def port_vadd_10  : RegionName := "vadd_10"
private def port_vslice_backward_3  : RegionName := "vslice_backward_3"

private def code (n : Nat)  : ComputeKernel :=
  let port_vadd_10 := port_vadd_10
  let port_vslice_backward_3 := port_vslice_backward_3
  triton {
    r108_z = tl.arange($(n))
    r108_value = tl.where((((r108_z % $(64)) >= $(0)) & ((r108_z % $(64)) < $(64)) & (((r108_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(port_vadd_10) + ((((r108_z / $(8192)) % $(8)) * $(4096)) + (((r108_z / $(64)) % $(128)) * $(32)) + ((((r108_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r108_value = r108_value.to(tl.bfloat16)
    r108_value = tl.broadcast_to(r108_value, [$(n)])
    tl.store($(port_vslice_backward_3) + r108_z, r108_value)
  }

private theorem exact_source  : (code 65536).surfaceBody = slice body 556 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 65536)
    (in0 : 32768 ≤ limits (port_vadd_10)) (out : n ≤ limits (port_vslice_backward_3)) :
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
    ∃ t, Trace (model M) limits (slice body 556 5) s t := by
  let t := evaluate M 65536 s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At556

namespace At561

private def port_vslice_backward_2  : RegionName := "vslice_backward_2"
private def port_vslice_backward_3  : RegionName := "vslice_backward_3"
private def port_vadd_12  : RegionName := "vadd_12"

private def code (n : Nat)  : ComputeKernel :=
  let port_vslice_backward_2 := port_vslice_backward_2
  let port_vslice_backward_3 := port_vslice_backward_3
  let port_vadd_12 := port_vadd_12
  triton {
    r109_z = tl.arange($(n))
    r109_value = (tl.load($(port_vslice_backward_2) + ((((r109_z / $(8192)) % $(8)) * $(8192)) + (((r109_z / $(64)) % $(128)) * $(64)) + (r109_z % $(64))), dtype=tl.bfloat16) + tl.load($(port_vslice_backward_3) + ((((r109_z / $(8192)) % $(8)) * $(8192)) + (((r109_z / $(64)) % $(128)) * $(64)) + (r109_z % $(64))), dtype=tl.bfloat16))
    r109_value = r109_value.to(tl.bfloat16)
    r109_value = tl.broadcast_to(r109_value, [$(n)])
    tl.store($(port_vadd_12) + r109_z, r109_value)
  }

private theorem exact_source  : (code 65536).surfaceBody = slice body 561 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 65536)
    (in0 : 65536 ≤ limits (port_vslice_backward_2)) (in1 : 65536 ≤ limits (port_vslice_backward_3)) (out : n ≤ limits (port_vadd_12)) :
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
    ∃ t, Trace (model M) limits (slice body 561 5) s t := by
  let t := evaluate M 65536 s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At561

namespace At566

private def port_vbmm_4  : RegionName := "vbmm_4"
private def port_vbmm_2  : RegionName := "vbmm_2"
private def port_vcat_8  : RegionName := "vcat_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_vbmm_4 := port_vbmm_4
  let port_vbmm_2 := port_vbmm_2
  let port_vcat_8 := port_vcat_8
  triton {
    r110_z = tl.arange($(n))
    r110_value = tl.where((r110_z % $(448)) < $(192), tl.load($(port_vbmm_4) + ((((((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z % $(448)) - $(0)) * $(128)) + ((r110_z / $(448)) % $(128))) / $(32768)) % $(8)) * $(32768)) + ((((((r110_z / $(57344)) % $(8)) * $(256)) + ((r110_z % $(448)) - $(0))) % $(256)) * $(128)) + ((r110_z / $(448)) % $(128))), dtype=tl.bfloat16), tl.load($(port_vbmm_2) + ((((((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z / $(448)) % $(128)) * $(256)) + ((r110_z % $(448)) - $(192))) / $(32768)) % $(8)) * $(32768)) + (((((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z / $(448)) % $(128)) * $(256)) + ((r110_z % $(448)) - $(192))) / $(256)) % $(128)) * $(256)) + (((((r110_z / $(57344)) % $(8)) * $(32768)) + (((r110_z / $(448)) % $(128)) * $(256)) + ((r110_z % $(448)) - $(192))) % $(256))), dtype=tl.bfloat16))
    r110_value = r110_value.to(tl.bfloat16)
    r110_value = tl.broadcast_to(r110_value, [$(n)])
    tl.store($(port_vcat_8) + r110_z, r110_value)
  }

private theorem exact_source  : (code 458752).surfaceBody = slice body 566 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 458752)
    (in0 : 262144 ≤ limits (port_vbmm_4)) (in1 : 262144 ≤ limits (port_vbmm_2)) (out : n ≤ limits (port_vcat_8)) :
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
    ∃ t, Trace (model M) limits (slice body 566 5) s t := by
  let t := evaluate M 458752 s
  exact ⟨t.val, pin ⟨t.property, safe M 458752 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At566

namespace At571

private def port_vbmm_5  : RegionName := "vbmm_5"
private def port_vadd_12  : RegionName := "vadd_12"
private def port_vcat_9  : RegionName := "vcat_9"

private def code (n : Nat)  : ComputeKernel :=
  let port_vbmm_5 := port_vbmm_5
  let port_vadd_12 := port_vadd_12
  let port_vcat_9 := port_vcat_9
  triton {
    r111_z = tl.arange($(n))
    r111_value = tl.where((r111_z % $(256)) < $(192), tl.load($(port_vbmm_5) + ((((((((r111_z / $(32768)) % $(8)) * $(32768)) + (((r111_z / $(256)) % $(128)) * $(256)) + ((r111_z % $(256)) - $(0))) / $(32768)) % $(8)) * $(32768)) + (((((((r111_z / $(32768)) % $(8)) * $(32768)) + (((r111_z / $(256)) % $(128)) * $(256)) + ((r111_z % $(256)) - $(0))) / $(256)) % $(128)) * $(256)) + (((((r111_z / $(32768)) % $(8)) * $(32768)) + (((r111_z / $(256)) % $(128)) * $(256)) + ((r111_z % $(256)) - $(0))) % $(256))), dtype=tl.bfloat16), tl.load($(port_vadd_12) + ((((r111_z / $(32768)) % $(8)) * $(8192)) + (((r111_z / $(256)) % $(128)) * $(64)) + (((r111_z % $(256)) - $(192)) % $(64))), dtype=tl.bfloat16))
    r111_value = r111_value.to(tl.bfloat16)
    r111_value = tl.broadcast_to(r111_value, [$(n)])
    tl.store($(port_vcat_9) + r111_z, r111_value)
  }

private theorem exact_source  : (code 262144).surfaceBody = slice body 571 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 262144)
    (in0 : 262144 ≤ limits (port_vbmm_5)) (in1 : 65536 ≤ limits (port_vadd_12)) (out : n ≤ limits (port_vcat_9)) :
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
    ∃ t, Trace (model M) limits (slice body 571 5) s t := by
  let t := evaluate M 262144 s
  exact ⟨t.val, pin ⟨t.property, safe M 262144 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At571

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceBridge.Pointwise.Slice556
