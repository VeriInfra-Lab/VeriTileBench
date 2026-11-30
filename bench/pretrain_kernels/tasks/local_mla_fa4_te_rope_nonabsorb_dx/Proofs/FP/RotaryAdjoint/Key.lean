import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)


open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Negate)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open VeriTile.Triton.FP.PermutePair (store16)

open RotaryMachine (machine bf16_negate bf16_add bf16_mul typed_zero)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Stage602

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 602).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  triton {
    r117_z = tl.arange($(rows))
    r117_value = (tl.load($(candidate_vsum_1_ptr) + ((((r117_z / $(64)) % $(2)) * $(8192)) + (((r117_z / $(128)) % $(128)) * $(64)) + (r117_z % $(64))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_27_ptr) + ((((r117_z / $(128)) % $(128)) * $(64)) + (r117_z % $(64))), dtype=tl.bfloat16))
    r117_value = r117_value.to(tl.bfloat16)
    r117_value = tl.broadcast_to(r117_value, [$(rows)])
    tl.store($(candidate_vmul_27_ptr) + r117_z, r117_value)
  }

private theorem source : (code 16384).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vmul_27")
    (bound0 : 16384 ≤ limits "candidate_vsum_1")
    (bound1 : 8192 ≤ limits "candidate_vto_copy_27") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_1" 16384)
    (input1 : FiniteMemory s "candidate_vto_copy_27" 8192) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vmul_27" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vmul_27" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 2) * 8192) + (((i / 128) % 128) * 64) + (i % 64))) (by omega)
  obtain ⟨word, cell1, trigSign, magnitude, finite⟩ := input1 (((((i / 128) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_1" 16384)
    (input1 : FiniteMemory s "candidate_vto_copy_27" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_27" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage602

namespace Stage607

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 607).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vmul_28_ptr : RegionName := "candidate_vmul_28"
  triton {
    r118_z = tl.arange($(rows))
    r118_value = (tl.load($(candidate_vsum_1_ptr) + ((((r118_z / $(64)) % $(2)) * $(8192)) + (((r118_z / $(128)) % $(128)) * $(64)) + (r118_z % $(64))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_26_ptr) + ((((r118_z / $(128)) % $(128)) * $(64)) + (r118_z % $(64))), dtype=tl.bfloat16))
    r118_value = r118_value.to(tl.bfloat16)
    r118_value = tl.broadcast_to(r118_value, [$(rows)])
    tl.store($(candidate_vmul_28_ptr) + r118_z, r118_value)
  }

private theorem source : (code 16384).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vmul_28")
    (bound0 : 16384 ≤ limits "candidate_vsum_1")
    (bound1 : 8192 ≤ limits "candidate_vto_copy_26") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_1" 16384)
    (input1 : FiniteMemory s "candidate_vto_copy_26" 8192) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vmul_28" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vmul_28" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 2) * 8192) + (((i / 128) % 128) * 64) + (i % 64))) (by omega)
  obtain ⟨word, cell1, trigSign, magnitude, finite⟩ := input1 (((((i / 128) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_1" 16384)
    (input1 : FiniteMemory s "candidate_vto_copy_26" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_28" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage607

namespace Stage612

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 612).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  let candidate_vselect_backward_1_ptr : RegionName := "candidate_vselect_backward_1"
  triton {
    r119_z = tl.arange($(rows))
    r119_value = tl.where(((r119_z % $(2)) == $(0)), tl.load($(candidate_vmul_27_ptr) + ((((r119_z / $(128)) % $(128)) * $(128)) + (((r119_z / $(64)) % $(2)) * $(64)) + (((r119_z / $(2)) % $(32)) * $(2)) + $(1)), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r119_value = r119_value.to(tl.bfloat16)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(candidate_vselect_backward_1_ptr) + r119_z, r119_value)
  }

private theorem source : (code 16384).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vselect_backward_1")
    (bound0 : 16384 ≤ limits "candidate_vmul_27") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_27" 16384) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vselect_backward_1" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vselect_backward_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (((i / 2) % 32) * 2) + 1)) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  all_goals rw [typed_zero]; exact ⟨Bool.false, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_27" 16384) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vselect_backward_1" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage612

namespace Stage617

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 617).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  let candidate_vneg_2_ptr : RegionName := "candidate_vneg_2"
  triton {
    r120_z = tl.arange($(rows))
    r120_value = -tl.load($(candidate_vmul_27_ptr) + ((((r120_z / $(64)) % $(128)) * $(128)) + (((r120_z / $(32)) % $(2)) * $(64)) + ((r120_z % $(32)) * $(2))), dtype=tl.bfloat16)
    r120_value = r120_value.to(tl.bfloat16)
    r120_value = tl.broadcast_to(r120_value, [$(rows)])
    tl.store($(candidate_vneg_2_ptr) + r120_z, r120_value)
  }

private theorem source : (code 8192).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vneg_2")
    (bound0 : 16384 ≤ limits "candidate_vmul_27") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_27" 16384) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vneg_2" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vneg_2" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 128) * 128) + (((i / 32) % 2) * 64) + ((i % 32) * 2))) (by omega)
  rw [cell0]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.negate (x := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_27" 16384) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_2" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage617

namespace Stage622

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 622).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_2_ptr : RegionName := "candidate_vneg_2"
  let candidate_vselect_backward_2_ptr : RegionName := "candidate_vselect_backward_2"
  triton {
    r121_z = tl.arange($(rows))
    r121_value = tl.where(((r121_z % $(2)) == $(1)), tl.load($(candidate_vneg_2_ptr) + ((((r121_z / $(128)) % $(128)) * $(64)) + (((r121_z / $(64)) % $(2)) * $(32)) + ((r121_z / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r121_value = r121_value.to(tl.bfloat16)
    r121_value = tl.broadcast_to(r121_value, [$(rows)])
    tl.store($(candidate_vselect_backward_2_ptr) + r121_z, r121_value)
  }

private theorem source : (code 16384).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vselect_backward_2")
    (bound0 : 8192 ≤ limits "candidate_vneg_2") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg_2" 8192) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vselect_backward_2" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vselect_backward_2" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 128) % 128) * 64) + (((i / 64) % 2) * 32) + ((i / 2) % 32))) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  all_goals rw [typed_zero]; exact ⟨Bool.false, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg_2" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vselect_backward_2" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage622

namespace Stage627

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 627).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vselect_backward_1_ptr : RegionName := "candidate_vselect_backward_1"
  let candidate_vselect_backward_2_ptr : RegionName := "candidate_vselect_backward_2"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  triton {
    r122_z = tl.arange($(rows))
    r122_value = (tl.load($(candidate_vselect_backward_1_ptr) + ((((r122_z / $(128)) % $(128)) * $(128)) + (((r122_z / $(64)) % $(2)) * $(64)) + (((r122_z / $(2)) % $(32)) * $(2)) + (r122_z % $(2))), dtype=tl.bfloat16) + tl.load($(candidate_vselect_backward_2_ptr) + ((((r122_z / $(128)) % $(128)) * $(128)) + (((r122_z / $(64)) % $(2)) * $(64)) + (((r122_z / $(2)) % $(32)) * $(2)) + (r122_z % $(2))), dtype=tl.bfloat16))
    r122_value = r122_value.to(tl.bfloat16)
    r122_value = tl.broadcast_to(r122_value, [$(rows)])
    tl.store($(candidate_vadd_12_ptr) + r122_z, r122_value)
  }

private theorem source : (code 16384).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vadd_12")
    (bound0 : 16384 ≤ limits "candidate_vselect_backward_1")
    (bound1 : 16384 ≤ limits "candidate_vselect_backward_2") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vselect_backward_1" 16384)
    (input1 : ZeroMemory s "candidate_vselect_backward_2" 16384) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vadd_12" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vadd_12" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (((i / 2) % 32) * 2) + (i % 2))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (((i / 2) % 32) * 2) + (i % 2))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vselect_backward_1" 16384)
    (input1 : ZeroMemory s "candidate_vselect_backward_2" 16384) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_12" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage627

namespace Stage632

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 632).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_28_ptr : RegionName := "candidate_vmul_28"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = (tl.load($(candidate_vmul_28_ptr) + ((((r123_z / $(128)) % $(128)) * $(128)) + (((r123_z / $(64)) % $(2)) * $(64)) + (r123_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vadd_12_ptr) + ((((r123_z / $(128)) % $(128)) * $(128)) + (((r123_z / $(64)) % $(2)) * $(64)) + (((((((r123_z / $(128)) % $(128)) * $(128)) + (((r123_z / $(64)) % $(2)) * $(64)) + (r123_z % $(64))) / $(2)) % $(32)) * $(2)) + (((((r123_z / $(128)) % $(128)) * $(128)) + (((r123_z / $(64)) % $(2)) * $(64)) + (r123_z % $(64))) % $(2))), dtype=tl.bfloat16))
    r123_value = r123_value.to(tl.bfloat16)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(candidate_vadd_13_ptr) + r123_z, r123_value)
  }

private theorem source : (code 16384).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vadd_13")
    (bound0 : 16384 ≤ limits "candidate_vmul_28")
    (bound1 : 16384 ≤ limits "candidate_vadd_12") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_28" 16384)
    (input1 : ZeroMemory s "candidate_vadd_12" 16384) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vadd_13" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vadd_13" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (i % 64))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (((((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (i % 64)) / 2) % 32) * 2) + (((((i / 128) % 128) * 128) + (((i / 64) % 2) * 64) + (i % 64)) % 2))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_28" 16384)
    (input1 : ZeroMemory s "candidate_vadd_12" 16384) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_13" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage632

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint
