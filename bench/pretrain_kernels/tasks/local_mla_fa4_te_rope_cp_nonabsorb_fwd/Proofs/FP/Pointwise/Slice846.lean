import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice846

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


namespace At846

private def port_candidate_vsub_16  : RegionName := "candidate_vsub_16"
private def port_candidate_vgt_7  : RegionName := "candidate_vgt_7"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsub_16 := port_candidate_vsub_16
  let port_candidate_vgt_7 := port_candidate_vgt_7
  triton {
    r166_z = tl.arange($(n))
    r166_value = (tl.cast((r166_z % $(8)), tl.int64) > tl.load($(port_candidate_vsub_16) + ((r166_z / $(8)) % $(4)), dtype=tl.int64))
    r166_value = tl.broadcast_to(r166_value, [$(n)])
    tl.store($(port_candidate_vgt_7) + r166_z, r166_value)
  }

private theorem exact_source  : (code 32).surfaceBody = slice body 846 4 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 32)
    (in0 : 4 ≤ limits (port_candidate_vsub_16)) (out : n ≤ limits (port_candidate_vgt_7)) :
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
    ∃ t, Trace (model M) limits (slice body 846 4) s t := by
  let t := evaluate M 32 s
  exact ⟨t.val, pin ⟨t.property, safe M 32 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At846

namespace At850

private def port_candidate_vgt_7  : RegionName := "candidate_vgt_7"
private def port_candidate_vmul_30  : RegionName := "candidate_vmul_30"
private def port_candidate_vmasked_fill_7  : RegionName := "candidate_vmasked_fill_7"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vgt_7 := port_candidate_vgt_7
  let port_candidate_vmul_30 := port_candidate_vmul_30
  let port_candidate_vmasked_fill_7 := port_candidate_vmasked_fill_7
  triton {
    r167_z = tl.arange($(n))
    r167_value = tl.where(tl.load($(port_candidate_vgt_7) + ((((r167_z / $(8)) % $(4)) * $(8)) + (r167_z % $(8))), dtype=tl.int1), -inf, tl.load($(port_candidate_vmul_30) + ((((r167_z / $(32)) % $(8)) * $(32)) + (((r167_z / $(8)) % $(4)) * $(8)) + (r167_z % $(8))), dtype=tl.float32))
    r167_value = r167_value.to(tl.float32)
    r167_value = tl.broadcast_to(r167_value, [$(n)])
    tl.store($(port_candidate_vmasked_fill_7) + r167_z, r167_value)
  }

private theorem exact_source  : (code 256).surfaceBody = slice body 850 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 256)
    (in0 : 32 ≤ limits (port_candidate_vgt_7)) (in1 : 256 ≤ limits (port_candidate_vmul_30)) (out : n ≤ limits (port_candidate_vmasked_fill_7)) :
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
    ∃ t, Trace (model M) limits (slice body 850 5) s t := by
  let t := evaluate M 256 s
  exact ⟨t.val, pin ⟨t.property, safe M 256 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At850

namespace At855

private def port_candidate_vmasked_fill_7  : RegionName := "candidate_vmasked_fill_7"
private def port_candidate_vsoftmax_7  : RegionName := "candidate_vsoftmax_7"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmasked_fill_7 := port_candidate_vmasked_fill_7
  let port_candidate_vsoftmax_7 := port_candidate_vsoftmax_7
  triton {
    r168_z = tl.arange($(n))
    r168_lane = tl.arange($(8))
    r168_row_values = tl.load($(port_candidate_vmasked_fill_7) + ((((r168_z[:, None] / $(32)) % $(8)) * $(32)) + (((r168_z[:, None] / $(8)) % $(4)) * $(8)) + (r168_lane[None, :] % $(8))), dtype=tl.float32)
    r168_maximum = tl.max(r168_row_values, axis=1, keep_dims=true)
    r168_weights = tl.exp(r168_row_values - r168_maximum)
    r168_total = tl.sum(r168_weights, axis=1)
    r168_maximum = tl.max(r168_row_values, axis=1)
    r168_value = tl.exp(tl.load($(port_candidate_vmasked_fill_7) + ((((r168_z / $(32)) % $(8)) * $(32)) + (((r168_z / $(8)) % $(4)) * $(8)) + (r168_z % $(8))), dtype=tl.float32) - r168_maximum) / r168_total
    r168_value = r168_value.to(tl.float32)
    r168_value = tl.broadcast_to(r168_value, [$(n)])
    tl.store($(port_candidate_vsoftmax_7) + r168_z, r168_value)
  }

private theorem exact_source  : (code 256).surfaceBody = slice body 855 11 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 256)
    (in0 : 256 ≤ limits (port_candidate_vmasked_fill_7)) (out : n ≤ limits (port_candidate_vsoftmax_7)) :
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
    ∃ t, Trace (model M) limits (slice body 855 11) s t := by
  let t := evaluate M 256 s
  exact ⟨t.val, pin ⟨t.property, safe M 256 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At855

namespace At866

private def port_candidate_vsoftmax_7  : RegionName := "candidate_vsoftmax_7"
private def port_candidate_vto_copy_52  : RegionName := "candidate_vto_copy_52"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsoftmax_7 := port_candidate_vsoftmax_7
  let port_candidate_vto_copy_52 := port_candidate_vto_copy_52
  triton {
    r169_z = tl.arange($(n))
    r169_value = tl.load($(port_candidate_vsoftmax_7) + ((((r169_z / $(32)) % $(8)) * $(32)) + (((r169_z / $(8)) % $(4)) * $(8)) + (r169_z % $(8))), dtype=tl.float32)
    r169_value = r169_value.to(tl.bfloat16)
    r169_value = tl.broadcast_to(r169_value, [$(n)])
    tl.store($(port_candidate_vto_copy_52) + r169_z, r169_value)
  }

private theorem exact_source  : (code 256).surfaceBody = slice body 866 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 256)
    (in0 : 256 ≤ limits (port_candidate_vsoftmax_7)) (out : n ≤ limits (port_candidate_vto_copy_52)) :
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
    ∃ t, Trace (model M) limits (slice body 866 5) s t := by
  let t := evaluate M 256 s
  exact ⟨t.val, pin ⟨t.property, safe M 256 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At866

namespace At875

private def port_candidate_vcat_12  : RegionName := "candidate_vcat_12"
private def port_candidate_vto_copy_53  : RegionName := "candidate_vto_copy_53"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_12 := port_candidate_vcat_12
  let port_candidate_vto_copy_53 := port_candidate_vto_copy_53
  triton {
    r171_z = tl.arange($(n))
    r171_value = tl.load($(port_candidate_vcat_12) + ((((r171_z / $(192)) % $(16)) * $(1536)) + (((r171_z / $(3072)) % $(8)) * $(192)) + (r171_z % $(192)) + $(24576)), dtype=tl.bfloat16)
    r171_value = r171_value.to(tl.float32)
    r171_value = tl.broadcast_to(r171_value, [$(n)])
    tl.store($(port_candidate_vto_copy_53) + r171_z, r171_value)
  }

private theorem exact_source  : (code 24576).surfaceBody = slice body 875 5 := by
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
    (in0 : 49152 ≤ limits (port_candidate_vcat_12)) (out : n ≤ limits (port_candidate_vto_copy_53)) :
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
    ∃ t, Trace (model M) limits (slice body 875 5) s t := by
  let t := evaluate M 24576 s
  exact ⟨t.val, pin ⟨t.property, safe M 24576 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At875

namespace At880

private def port_candidate_vcat_13  : RegionName := "candidate_vcat_13"
private def port_candidate_vto_copy_54  : RegionName := "candidate_vto_copy_54"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_13 := port_candidate_vcat_13
  let port_candidate_vto_copy_54 := port_candidate_vto_copy_54
  triton {
    r172_z = tl.arange($(n))
    r172_value = tl.load($(port_candidate_vcat_13) + ((((r172_z / $(192)) % $(32)) * $(1536)) + (((r172_z / $(6144)) % $(8)) * $(192)) + (r172_z % $(192)) + $(98304)), dtype=tl.bfloat16)
    r172_value = r172_value.to(tl.float32)
    r172_value = tl.broadcast_to(r172_value, [$(n)])
    tl.store($(port_candidate_vto_copy_54) + r172_z, r172_value)
  }

private theorem exact_source  : (code 49152).surfaceBody = slice body 880 5 := by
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
    (in0 : 196608 ≤ limits (port_candidate_vcat_13)) (out : n ≤ limits (port_candidate_vto_copy_54)) :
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
    ∃ t, Trace (model M) limits (slice body 880 5) s t := by
  let t := evaluate M 49152 s
  exact ⟨t.val, pin ⟨t.property, safe M 49152 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At880

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice846
