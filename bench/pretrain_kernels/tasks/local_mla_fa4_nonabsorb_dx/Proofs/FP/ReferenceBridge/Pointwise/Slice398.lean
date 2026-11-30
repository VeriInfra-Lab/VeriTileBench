import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceForwardTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceBridge.Pointwise.Slice398

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceForwardTransfer (newBounds)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := ReferenceForwardTransfer.newBody
noncomputable abbrev limits := ReferenceForwardTransfer.newBounds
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


namespace At398

private def port_vsum_1  : RegionName := "vsum_1"
private def port_vmul_24  : RegionName := "vmul_24"

private def code (n : Nat)  : ComputeKernel :=
  let port_vsum_1 := port_vsum_1
  let port_vmul_24 := port_vmul_24
  triton {
    r75_z = tl.arange($(n))
    r75_value = (tl.load($(port_vsum_1) + ((((r75_z / $(4096)) % $(2)) * $(8192)) + (((r75_z / $(32)) % $(128)) * $(64)) + (r75_z % $(32))), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r75_value = r75_value.to(tl.bfloat16)
    r75_value = tl.broadcast_to(r75_value, [$(n)])
    tl.store($(port_vmul_24) + r75_z, r75_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 398 5 := by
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
    (in0 : 16384 ≤ limits (port_vsum_1)) (out : n ≤ limits (port_vmul_24)) :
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
    ∃ t, Trace (model M) limits (slice body 398 5) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At398

namespace At403

private def port_vmul_21  : RegionName := "vmul_21"
private def port_vmul_24  : RegionName := "vmul_24"
private def port_vadd_8  : RegionName := "vadd_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_vmul_21 := port_vmul_21
  let port_vmul_24 := port_vmul_24
  let port_vadd_8 := port_vadd_8
  triton {
    r76_z = tl.arange($(n))
    r76_value = (tl.load($(port_vmul_21) + ((((r76_z / $(4096)) % $(2)) * $(4096)) + (((r76_z / $(32)) % $(128)) * $(32)) + (r76_z % $(32))), dtype=tl.bfloat16) + tl.load($(port_vmul_24) + ((((r76_z / $(4096)) % $(2)) * $(4096)) + (((r76_z / $(32)) % $(128)) * $(32)) + (r76_z % $(32))), dtype=tl.bfloat16))
    r76_value = r76_value.to(tl.bfloat16)
    r76_value = tl.broadcast_to(r76_value, [$(n)])
    tl.store($(port_vadd_8) + r76_z, r76_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 403 5 := by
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
    (in0 : 8192 ≤ limits (port_vmul_21)) (in1 : 8192 ≤ limits (port_vmul_24)) (out : n ≤ limits (port_vadd_8)) :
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
    ∃ t, Trace (model M) limits (slice body 403 5) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At403

namespace At408

private def port_vbmm_5  : RegionName := "vbmm_5"
private def port_vmul_25  : RegionName := "vmul_25"

private def code (n : Nat)  : ComputeKernel :=
  let port_vbmm_5 := port_vbmm_5
  let port_vmul_25 := port_vmul_25
  triton {
    r77_z = tl.arange($(n))
    r77_value = (tl.load($(port_vbmm_5) + ((((r77_z / $(32768)) % $(2)) * $(196608)) + (((r77_z / $(4096)) % $(8)) * $(24576)) + (((r77_z / $(32)) % $(128)) * $(192)) + (r77_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r77_value = r77_value.to(tl.bfloat16)
    r77_value = tl.broadcast_to(r77_value, [$(n)])
    tl.store($(port_vmul_25) + r77_z, r77_value)
  }

private theorem exact_source  : (code 65536).surfaceBody = slice body 408 5 := by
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
    (in0 : 393216 ≤ limits (port_vbmm_5)) (out : n ≤ limits (port_vmul_25)) :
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
    ∃ t, Trace (model M) limits (slice body 408 5) s t := by
  let t := evaluate M 65536 s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At408

namespace At413

private def port_vbmm_5  : RegionName := "vbmm_5"
private def port_vmul_26  : RegionName := "vmul_26"

private def code (n : Nat)  : ComputeKernel :=
  let port_vbmm_5 := port_vbmm_5
  let port_vmul_26 := port_vmul_26
  triton {
    r78_z = tl.arange($(n))
    r78_value = (tl.load($(port_vbmm_5) + ((((r78_z / $(32768)) % $(2)) * $(196608)) + (((r78_z / $(4096)) % $(8)) * $(24576)) + (((r78_z / $(32)) % $(128)) * $(192)) + (r78_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r78_value = r78_value.to(tl.bfloat16)
    r78_value = tl.broadcast_to(r78_value, [$(n)])
    tl.store($(port_vmul_26) + r78_z, r78_value)
  }

private theorem exact_source  : (code 65536).surfaceBody = slice body 413 5 := by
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
    (in0 : 393216 ≤ limits (port_vbmm_5)) (out : n ≤ limits (port_vmul_26)) :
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
    ∃ t, Trace (model M) limits (slice body 413 5) s t := by
  let t := evaluate M 65536 s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At413

namespace At418

private def port_vbmm_5  : RegionName := "vbmm_5"
private def port_vneg_1  : RegionName := "vneg_1"

private def code (n : Nat)  : ComputeKernel :=
  let port_vbmm_5 := port_vbmm_5
  let port_vneg_1 := port_vneg_1
  triton {
    r79_z = tl.arange($(n))
    r79_value = -tl.load($(port_vbmm_5) + ((((r79_z / $(32768)) % $(2)) * $(196608)) + (((r79_z / $(4096)) % $(8)) * $(24576)) + (((r79_z / $(32)) % $(128)) * $(192)) + (r79_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r79_value = r79_value.to(tl.bfloat16)
    r79_value = tl.broadcast_to(r79_value, [$(n)])
    tl.store($(port_vneg_1) + r79_z, r79_value)
  }

private theorem exact_source  : (code 65536).surfaceBody = slice body 418 5 := by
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
    (in0 : 393216 ≤ limits (port_vbmm_5)) (out : n ≤ limits (port_vneg_1)) :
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
    ∃ t, Trace (model M) limits (slice body 418 5) s t := by
  let t := evaluate M 65536 s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At418

namespace At423

private def port_vneg_1  : RegionName := "vneg_1"
private def port_vmul_27  : RegionName := "vmul_27"

private def code (n : Nat)  : ComputeKernel :=
  let port_vneg_1 := port_vneg_1
  let port_vmul_27 := port_vmul_27
  triton {
    r80_z = tl.arange($(n))
    r80_value = (tl.load($(port_vneg_1) + ((((r80_z / $(32768)) % $(2)) * $(32768)) + (((r80_z / $(4096)) % $(8)) * $(4096)) + (((r80_z / $(32)) % $(128)) * $(32)) + (r80_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r80_value = r80_value.to(tl.bfloat16)
    r80_value = tl.broadcast_to(r80_value, [$(n)])
    tl.store($(port_vmul_27) + r80_z, r80_value)
  }

private theorem exact_source  : (code 65536).surfaceBody = slice body 423 5 := by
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
    (in0 : 65536 ≤ limits (port_vneg_1)) (out : n ≤ limits (port_vmul_27)) :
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
    ∃ t, Trace (model M) limits (slice body 423 5) s t := by
  let t := evaluate M 65536 s
  exact ⟨t.val, pin ⟨t.property, safe M 65536 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At423

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceBridge.Pointwise.Slice398
