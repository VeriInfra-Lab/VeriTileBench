import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd
open FiniteAngleCast (FiniteMemory)
open AdjointModel (machine bf16_mul bf16_add bf16_negate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Stage960

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_4 : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_42 : RegionName := "candidate_vmul_42"
  triton {
    r190_z = tl.arange($(rows))
    r190_value = (tl.load($(candidate_vsum_4) + ((((r190_z / $(32)) % $(128)) * $(64)) + (r190_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r190_z / $(32)) % $(128)) * $(64)) + (r190_z % $(32))), dtype=tl.bfloat16))
    r190_value = r190_value.to(tl.bfloat16)
    r190_value = tl.broadcast_to(r190_value, [$(rows)])
    tl.store($(candidate_vmul_42) + r190_z, r190_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 960).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vmul_42") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_4" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_15" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap1

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_42" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_42" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32) + 32) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_42" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage960

namespace Stage965

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_4 : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_43 : RegionName := "candidate_vmul_43"
  triton {
    r191_z = tl.arange($(rows))
    r191_value = (tl.load($(candidate_vsum_4) + ((((r191_z / $(32)) % $(128)) * $(64)) + (r191_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r191_z / $(32)) % $(128)) * $(64)) + (r191_z % $(32))), dtype=tl.bfloat16))
    r191_value = r191_value.to(tl.bfloat16)
    r191_value = tl.broadcast_to(r191_value, [$(rows)])
    tl.store($(candidate_vmul_43) + r191_z, r191_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 965).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vmul_43") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_4" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_14" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap1

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_43" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_43" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32) + 32) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_43" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage965

namespace Stage970

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_4 : RegionName := "candidate_vsum_4"
  let candidate_vneg : RegionName := "candidate_vneg"
  triton {
    r192_z = tl.arange($(rows))
    r192_value = -tl.load($(candidate_vsum_4) + ((((r192_z / $(32)) % $(128)) * $(64)) + (r192_z % $(32))), dtype=tl.bfloat16)
    r192_value = r192_value.to(tl.bfloat16)
    r192_value = tl.broadcast_to(r192_value, [$(rows)])
    tl.store($(candidate_vneg) + r192_z, r192_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 970).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vneg") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_4" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vneg" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vneg" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := ZeroWords.negate
    (x := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left⟩

#axiomsClean execute
end Stage970

namespace Stage975

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg : RegionName := "candidate_vneg"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_44 : RegionName := "candidate_vmul_44"
  triton {
    r193_z = tl.arange($(rows))
    r193_value = (tl.load($(candidate_vneg) + ((((r193_z / $(32)) % $(128)) * $(32)) + (r193_z % $(32))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r193_z / $(32)) % $(128)) * $(64)) + (r193_z % $(32))), dtype=tl.bfloat16))
    r193_value = r193_value.to(tl.bfloat16)
    r193_value = tl.broadcast_to(r193_value, [$(rows)])
    tl.store($(candidate_vmul_44) + r193_z, r193_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 975).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vmul_44") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vneg" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_15" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap1

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vneg" 4096)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_44" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_44" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vneg" 4096)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_44" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage975

namespace Stage980

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_43 : RegionName := "candidate_vmul_43"
  let candidate_vmul_44 : RegionName := "candidate_vmul_44"
  let candidate_vadd_19 : RegionName := "candidate_vadd_19"
  triton {
    r194_z = tl.arange($(rows))
    r194_value = (tl.load($(candidate_vmul_43) + ((((r194_z / $(32)) % $(128)) * $(32)) + (r194_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_44) + ((((r194_z / $(32)) % $(128)) * $(32)) + (r194_z % $(32))), dtype=tl.bfloat16))
    r194_value = r194_value.to(tl.bfloat16)
    r194_value = tl.broadcast_to(r194_value, [$(rows)])
    tl.store($(candidate_vadd_19) + r194_z, r194_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 980).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vadd_19") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vmul_43" := by decide +kernel
  have cap1 : 4096 ≤ limits "candidate_vmul_44" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap1

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_43" 4096)
    (right : ZeroMemory s "candidate_vmul_44" 4096) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vadd_19" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vadd_19" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_43" 4096)
    (right : ZeroMemory s "candidate_vmul_44" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_19" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage980

namespace Stage985

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_4 : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_45 : RegionName := "candidate_vmul_45"
  triton {
    r195_z = tl.arange($(rows))
    r195_value = (tl.load($(candidate_vsum_4) + ((((r195_z / $(32)) % $(128)) * $(64)) + (r195_z % $(32))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r195_z / $(32)) % $(128)) * $(64)) + (r195_z % $(32))), dtype=tl.bfloat16))
    r195_value = r195_value.to(tl.bfloat16)
    r195_value = tl.broadcast_to(r195_value, [$(rows)])
    tl.store($(candidate_vmul_45) + r195_z, r195_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 985).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vmul_45") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_4" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_14" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap1

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_45" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_45" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_4" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_45" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage985

namespace Stage990

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_42 : RegionName := "candidate_vmul_42"
  let candidate_vmul_45 : RegionName := "candidate_vmul_45"
  let candidate_vadd_20 : RegionName := "candidate_vadd_20"
  triton {
    r196_z = tl.arange($(rows))
    r196_value = (tl.load($(candidate_vmul_42) + ((((r196_z / $(32)) % $(128)) * $(32)) + (r196_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_45) + ((((r196_z / $(32)) % $(128)) * $(32)) + (r196_z % $(32))), dtype=tl.bfloat16))
    r196_value = r196_value.to(tl.bfloat16)
    r196_value = tl.broadcast_to(r196_value, [$(rows)])
    tl.store($(candidate_vadd_20) + r196_z, r196_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 990).take 5

private theorem source : (code 4096).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (machine rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits "candidate_vadd_20") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vmul_42" := by decide +kernel
  have cap1 : 4096 ≤ limits "candidate_vmul_45" := by decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have live := i.isLt
    first
    | exact live.trans_le fit
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) cap1

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_42" 4096)
    (right : ZeroMemory s "candidate_vmul_45" 4096) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vadd_20" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vadd_20" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_42" 4096)
    (right : ZeroMemory s "candidate_vmul_45" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_20" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage990

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
