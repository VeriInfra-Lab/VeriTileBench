import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice540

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


namespace At540

private def port_candidate_vsoftmax_2  : RegionName := "candidate_vsoftmax_2"
private def port_candidate_vto_copy_37  : RegionName := "candidate_vto_copy_37"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vsoftmax_2 := port_candidate_vsoftmax_2
  let port_candidate_vto_copy_37 := port_candidate_vto_copy_37
  triton {
    r104_z = tl.arange($(n))
    r104_value = tl.load($(port_candidate_vsoftmax_2) + ((((r104_z / $(256)) % $(8)) * $(256)) + (((r104_z / $(16)) % $(16)) * $(16)) + (r104_z % $(16))), dtype=tl.float32)
    r104_value = r104_value.to(tl.bfloat16)
    r104_value = tl.broadcast_to(r104_value, [$(n)])
    tl.store($(port_candidate_vto_copy_37) + r104_z, r104_value)
  }

private theorem exact_source  : (code 2048).surfaceBody = slice body 540 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 2048)
    (in0 : 2048 ≤ limits (port_candidate_vsoftmax_2)) (out : n ≤ limits (port_candidate_vto_copy_37)) :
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
    ∃ t, Trace (model M) limits (slice body 540 5) s t := by
  let t := evaluate M 2048 s
  exact ⟨t.val, pin ⟨t.property, safe M 2048 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At540

namespace At549

private def port_candidate_vbmm_5  : RegionName := "candidate_vbmm_5"
private def port_candidate_vbmm_7  : RegionName := "candidate_vbmm_7"
private def port_candidate_vbmm_9  : RegionName := "candidate_vbmm_9"
private def port_candidate_vcat_8  : RegionName := "candidate_vcat_8"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_5 := port_candidate_vbmm_5
  let port_candidate_vbmm_7 := port_candidate_vbmm_7
  let port_candidate_vbmm_9 := port_candidate_vbmm_9
  let port_candidate_vcat_8 := port_candidate_vcat_8
  triton {
    r106_z = tl.arange($(n))
    r106_value = tl.where(((r106_z / $(1024)) % $(32)) < $(12), tl.load($(port_candidate_vbmm_5) + ((((((((r106_z / $(128)) % $(8)) * $(1536)) + ((((r106_z / $(1024)) % $(32)) - $(0)) * $(128)) + (r106_z % $(128))) / $(1536)) % $(8)) * $(1536)) + ((((((r106_z / $(128)) % $(8)) * $(12)) + (((r106_z / $(1024)) % $(32)) - $(0))) % $(12)) * $(128)) + (r106_z % $(128))), dtype=tl.bfloat16), tl.where(((r106_z / $(1024)) % $(32)) < $(16), tl.load($(port_candidate_vbmm_7) + ((((((((r106_z / $(128)) % $(8)) * $(512)) + ((((r106_z / $(1024)) % $(32)) - $(12)) * $(128)) + (r106_z % $(128))) / $(512)) % $(8)) * $(512)) + ((((((r106_z / $(128)) % $(8)) * $(4)) + (((r106_z / $(1024)) % $(32)) - $(12))) % $(4)) * $(128)) + (r106_z % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vbmm_9) + ((((((((r106_z / $(128)) % $(8)) * $(2048)) + ((((r106_z / $(1024)) % $(32)) - $(16)) * $(128)) + (r106_z % $(128))) / $(2048)) % $(8)) * $(2048)) + ((((((r106_z / $(128)) % $(8)) * $(16)) + (((r106_z / $(1024)) % $(32)) - $(16))) % $(16)) * $(128)) + (r106_z % $(128))), dtype=tl.bfloat16)))
    r106_value = r106_value.to(tl.bfloat16)
    r106_value = tl.broadcast_to(r106_value, [$(n)])
    tl.store($(port_candidate_vcat_8) + r106_z, r106_value)
  }

private theorem exact_source  : (code 32768).surfaceBody = slice body 549 5 := by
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
    (in0 : 12288 ≤ limits (port_candidate_vbmm_5)) (in1 : 4096 ≤ limits (port_candidate_vbmm_7)) (in2 : 16384 ≤ limits (port_candidate_vbmm_9)) (out : n ≤ limits (port_candidate_vcat_8)) :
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
theorem evaluate_trace (M : Algebra Word) (s : State Word) :
    Trace (model M) limits (slice body 549 5) s (evaluate M 32768 s).val := by
  let t := evaluate M 32768 s
  exact pin ⟨t.property, safe M 32768 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

theorem execute (M : Algebra Word) (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 549 5) s t :=
  ⟨_, evaluate_trace M s⟩

#axiomsClean evaluate_trace
#axiomsClean execute

set_option maxRecDepth 2500 in
theorem first_mem (M : Algebra Word) (n : Nat) (s : State Word)
    (g : Fin 8) (i : Fin 128) (fits : 1024 ≤ n) :
    (evaluate M n s).val.mem "candidate_vcat_8" (g.val * 128 + i.val) =
      Cell.mk .bf16 ((model M).cast none .bf16 .bf16
        ((s.mem "candidate_vbmm_5" (g.val * 1536 + i.val)).read .bf16)) := by
  let addr := g.val * 128 + i.val
  have hg := g.isLt
  have hi := i.isLt
  have inside : addr < n := by dsimp [addr]; omega
  have row : addr / 1024 % 32 = 0 := by dsimp [addr]; omega
  have head : addr / 128 % 8 = g.val := by dsimp [addr]; omega
  have lane : addr % 128 = i.val := by dsimp [addr]; omega
  have div : (g.val * 1536 + i.val) / 1536 % 8 = g.val := by omega
  change (evaluate M n s).val.mem port_candidate_vcat_8 addr = _
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at n port_candidate_vcat_8 _ _ addr inside]
  simp only [bop, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
    integralFloorDiv, ofFloat, toFloat, row, head, lane,
    Nat.zero_sub, Nat.add_zero, Nat.zero_mul, Nat.zero_mod, Nat.mul_mod_right,
    div, if_pos (by decide : (0 : Nat) < 12), port_candidate_vbmm_5]

#axiomsClean first_mem

end At549

namespace At562

private def port_candidate_vmm_1  : RegionName := "candidate_vmm_1"
private def port_candidate_vadd_6  : RegionName := "candidate_vadd_6"
private def port_candidate_vcat_9  : RegionName := "candidate_vcat_9"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1
  let port_candidate_vadd_6 := port_candidate_vadd_6
  let port_candidate_vcat_9 := port_candidate_vcat_9
  triton {
    r109_z = tl.arange($(n))
    r109_value = tl.where((r109_z % $(192)) < $(128), tl.load($(port_candidate_vmm_1) + ((((((((r109_z / $(1536)) % $(32)) * $(1024)) + (((r109_z / $(192)) % $(8)) * $(128)) + ((r109_z % $(192)) - $(0)) + $(32768)) / $(1024)) % $(128)) * $(1536)) + (((((((r109_z / $(1536)) % $(32)) * $(1024)) + (((r109_z / $(192)) % $(8)) * $(128)) + ((r109_z % $(192)) - $(0)) + $(32768)) / $(128)) % $(8)) * $(192)) + (((((r109_z / $(1536)) % $(32)) * $(1024)) + (((r109_z / $(192)) % $(8)) * $(128)) + ((r109_z % $(192)) - $(0)) + $(32768)) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vadd_6) + ((((((((r109_z / $(1536)) % $(32)) * $(512)) + (((r109_z / $(192)) % $(8)) * $(64)) + ((r109_z % $(192)) - $(128)) + $(16384)) / $(512)) % $(128)) * $(512)) + (((((((r109_z / $(1536)) % $(32)) * $(512)) + (((r109_z / $(192)) % $(8)) * $(64)) + ((r109_z % $(192)) - $(128)) + $(16384)) / $(64)) % $(8)) * $(64)) + (((((r109_z / $(1536)) % $(32)) * $(512)) + (((r109_z / $(192)) % $(8)) * $(64)) + ((r109_z % $(192)) - $(128)) + $(16384)) % $(64))), dtype=tl.bfloat16))
    r109_value = r109_value.to(tl.bfloat16)
    r109_value = tl.broadcast_to(r109_value, [$(n)])
    tl.store($(port_candidate_vcat_9) + r109_z, r109_value)
  }

private theorem exact_source  : (code 49152).surfaceBody = slice body 562 5 := by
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
    (in0 : 196608 ≤ limits (port_candidate_vmm_1)) (in1 : 65536 ≤ limits (port_candidate_vadd_6)) (out : n ≤ limits (port_candidate_vcat_9)) :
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
    ∃ t, Trace (model M) limits (slice body 562 5) s t := by
  let t := evaluate M 49152 s
  exact ⟨t.val, pin ⟨t.property, safe M 49152 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At562

namespace At567

private def port_candidate_vbmm_10  : RegionName := "candidate_vbmm_10"
private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vcat_10  : RegionName := "candidate_vcat_10"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_10 := port_candidate_vbmm_10
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vcat_10 := port_candidate_vcat_10
  triton {
    r110_z = tl.arange($(n))
    r110_value = tl.where((r110_z % $(192)) < $(128), tl.load($(port_candidate_vbmm_10) + ((((((((r110_z / $(1536)) % $(128)) * $(1024)) + (((r110_z / $(192)) % $(8)) * $(128)) + ((r110_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1024)) + (((((((r110_z / $(1536)) % $(128)) * $(1024)) + (((r110_z / $(192)) % $(8)) * $(128)) + ((r110_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r110_z / $(1536)) % $(128)) * $(1024)) + (((r110_z / $(192)) % $(8)) * $(128)) + ((r110_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vindex_2) + ((((r110_z / $(1536)) % $(128)) * $(320)) + ((((r110_z % $(192)) - $(128)) + $(256)) % $(320))), dtype=tl.bfloat16))
    r110_value = r110_value.to(tl.bfloat16)
    r110_value = tl.broadcast_to(r110_value, [$(n)])
    tl.store($(port_candidate_vcat_10) + r110_z, r110_value)
  }

private theorem exact_source  : (code 196608).surfaceBody = slice body 567 5 := by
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
    (in0 : 131072 ≤ limits (port_candidate_vbmm_10)) (in1 : 40960 ≤ limits (port_candidate_vindex_2)) (out : n ≤ limits (port_candidate_vcat_10)) :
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
    ∃ t, Trace (model M) limits (slice body 567 5) s t := by
  let t := evaluate M 196608 s
  exact ⟨t.val, pin ⟨t.property, safe M 196608 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At567

namespace At572

private def port_candidate_vcat_9  : RegionName := "candidate_vcat_9"
private def port_candidate_vto_copy_38  : RegionName := "candidate_vto_copy_38"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_9 := port_candidate_vcat_9
  let port_candidate_vto_copy_38 := port_candidate_vto_copy_38
  triton {
    r111_z = tl.arange($(n))
    r111_value = tl.load($(port_candidate_vcat_9) + ((((r111_z / $(192)) % $(12)) * $(1536)) + (((r111_z / $(2304)) % $(8)) * $(192)) + (r111_z % $(192))), dtype=tl.bfloat16)
    r111_value = r111_value.to(tl.float32)
    r111_value = tl.broadcast_to(r111_value, [$(n)])
    tl.store($(port_candidate_vto_copy_38) + r111_z, r111_value)
  }

private theorem exact_source  : (code 18432).surfaceBody = slice body 572 5 := by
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
    (in0 : 49152 ≤ limits (port_candidate_vcat_9)) (out : n ≤ limits (port_candidate_vto_copy_38)) :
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
    ∃ t, Trace (model M) limits (slice body 572 5) s t := by
  let t := evaluate M 18432 s
  exact ⟨t.val, pin ⟨t.property, safe M 18432 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At572

namespace At577

private def port_candidate_vcat_10  : RegionName := "candidate_vcat_10"
private def port_candidate_vto_copy_39  : RegionName := "candidate_vto_copy_39"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_10 := port_candidate_vcat_10
  let port_candidate_vto_copy_39 := port_candidate_vto_copy_39
  triton {
    r112_z = tl.arange($(n))
    r112_value = tl.load($(port_candidate_vcat_10) + ((((r112_z / $(192)) % $(48)) * $(1536)) + (((r112_z / $(9216)) % $(8)) * $(192)) + (r112_z % $(192))), dtype=tl.bfloat16)
    r112_value = r112_value.to(tl.float32)
    r112_value = tl.broadcast_to(r112_value, [$(n)])
    tl.store($(port_candidate_vto_copy_39) + r112_z, r112_value)
  }

private theorem exact_source  : (code 73728).surfaceBody = slice body 577 5 := by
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
    (in0 : 196608 ≤ limits (port_candidate_vcat_10)) (out : n ≤ limits (port_candidate_vto_copy_39)) :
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
    ∃ t, Trace (model M) limits (slice body 577 5) s t := by
  let t := evaluate M 73728 s
  exact ⟨t.val, pin ⟨t.property, safe M 73728 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At577

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice540
