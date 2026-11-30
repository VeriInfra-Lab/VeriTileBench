import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine bf16_mul bf16_add bf16_negate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Stage951

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 951).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_27_ptr : RegionName := "candidate_vto_copy_27"
  let candidate_vmul_44_ptr : RegionName := "candidate_vmul_44"
  triton {
    r188_z = tl.arange($(rows))
    r188_value = (tl.load($(candidate_vsum_4_ptr) + ((((r188_z / $(64)) % $(128)) * $(64)) + (r188_z % $(64))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_27_ptr) + ((((r188_z / $(64)) % $(128)) * $(64)) + (r188_z % $(64))), dtype=tl.bfloat16))
    r188_value = r188_value.to(tl.bfloat16)
    r188_value = tl.broadcast_to(r188_value, [$(rows)])
    tl.store($(candidate_vmul_44_ptr) + r188_z, r188_value)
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
    (write : rows ≤ limits "candidate_vmul_44")
    (bound0 : 8192 ≤ limits "candidate_vsum_4")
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
    (input0 : ZeroMemory s "candidate_vsum_4" 8192)
    (input1 : FiniteMemory s "candidate_vto_copy_27" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vmul_44" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vmul_44" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 128) * 64) + (i % 64))) (by omega)
  obtain ⟨word, cell1, trigSign, magnitude, finite⟩ := input1 (((((i / 64) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_4" 8192)
    (input1 : FiniteMemory s "candidate_vto_copy_27" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_44" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage951

namespace Stage956

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 956).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_26_ptr : RegionName := "candidate_vto_copy_26"
  let candidate_vmul_45_ptr : RegionName := "candidate_vmul_45"
  triton {
    r189_z = tl.arange($(rows))
    r189_value = (tl.load($(candidate_vsum_4_ptr) + ((((r189_z / $(64)) % $(128)) * $(64)) + (r189_z % $(64))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_26_ptr) + ((((r189_z / $(64)) % $(128)) * $(64)) + (r189_z % $(64))), dtype=tl.bfloat16))
    r189_value = r189_value.to(tl.bfloat16)
    r189_value = tl.broadcast_to(r189_value, [$(rows)])
    tl.store($(candidate_vmul_45_ptr) + r189_z, r189_value)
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
    (write : rows ≤ limits "candidate_vmul_45")
    (bound0 : 8192 ≤ limits "candidate_vsum_4")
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
    (input0 : ZeroMemory s "candidate_vsum_4" 8192)
    (input1 : FiniteMemory s "candidate_vto_copy_26" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vmul_45" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vmul_45" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 128) * 64) + (i % 64))) (by omega)
  obtain ⟨word, cell1, trigSign, magnitude, finite⟩ := input1 (((((i / 64) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_4" 8192)
    (input1 : FiniteMemory s "candidate_vto_copy_26" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_45" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage956

namespace Stage961

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 961).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_44_ptr : RegionName := "candidate_vmul_44"
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  triton {
    r190_z = tl.arange($(rows))
    r190_value = tl.where(((r190_z % $(2)) == $(0)), tl.load($(candidate_vmul_44_ptr) + ((((r190_z / $(64)) % $(128)) * $(64)) + (((r190_z / $(2)) % $(32)) * $(2)) + $(1)), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r190_value = r190_value.to(tl.bfloat16)
    r190_value = tl.broadcast_to(r190_value, [$(rows)])
    tl.store($(candidate_vselect_backward_ptr) + r190_z, r190_value)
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
    (write : rows ≤ limits "candidate_vselect_backward")
    (bound0 : 8192 ≤ limits "candidate_vmul_44") :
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
    (input0 : ZeroMemory s "candidate_vmul_44" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vselect_backward" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vselect_backward" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 64) % 128) * 64) + (((i / 2) % 32) * 2) + 1)) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [local_mla_fa4_absorb_varlen_dx.AdjointModel.literal_zero,
      local_mla_fa4_absorb_varlen_dx.AdjointModel.narrow,
      local_mla_fa4_absorb_varlen_dx.GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_44" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vselect_backward" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage961

namespace Stage966

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 966).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_44_ptr : RegionName := "candidate_vmul_44"
  let candidate_vneg_2_ptr : RegionName := "candidate_vneg_2"
  triton {
    r191_z = tl.arange($(rows))
    r191_value = -tl.load($(candidate_vmul_44_ptr) + ((((r191_z / $(32)) % $(128)) * $(64)) + ((r191_z % $(32)) * $(2))), dtype=tl.bfloat16)
    r191_value = r191_value.to(tl.bfloat16)
    r191_value = tl.broadcast_to(r191_value, [$(rows)])
    tl.store($(candidate_vneg_2_ptr) + r191_z, r191_value)
  }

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
    (write : rows ≤ limits "candidate_vneg_2")
    (bound0 : 8192 ≤ limits "candidate_vmul_44") :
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
    (input0 : ZeroMemory s "candidate_vmul_44" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vneg_2" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vneg_2" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32) % 128) * 64) + ((i % 32) * 2))) (by omega)
  rw [cell0]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.negate (x := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_44" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_2" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage966

namespace Stage971

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 971).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_2_ptr : RegionName := "candidate_vneg_2"
  let candidate_vselect_backward_1_ptr : RegionName := "candidate_vselect_backward_1"
  triton {
    r192_z = tl.arange($(rows))
    r192_value = tl.where(((r192_z % $(2)) == $(1)), tl.load($(candidate_vneg_2_ptr) + ((((r192_z / $(64)) % $(128)) * $(32)) + ((r192_z / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r192_value = r192_value.to(tl.bfloat16)
    r192_value = tl.broadcast_to(r192_value, [$(rows)])
    tl.store($(candidate_vselect_backward_1_ptr) + r192_z, r192_value)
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
    (write : rows ≤ limits "candidate_vselect_backward_1")
    (bound0 : 4096 ≤ limits "candidate_vneg_2") :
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
    (input0 : ZeroMemory s "candidate_vneg_2" 4096) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vselect_backward_1" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vselect_backward_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 64) % 128) * 32) + ((i / 2) % 32))) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [local_mla_fa4_absorb_varlen_dx.AdjointModel.literal_zero,
      local_mla_fa4_absorb_varlen_dx.AdjointModel.narrow,
      local_mla_fa4_absorb_varlen_dx.GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg_2" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vselect_backward_1" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage971

namespace Stage976

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 976).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  let candidate_vselect_backward_1_ptr : RegionName := "candidate_vselect_backward_1"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  triton {
    r193_z = tl.arange($(rows))
    r193_value = (tl.load($(candidate_vselect_backward_ptr) + ((((r193_z / $(64)) % $(128)) * $(64)) + (((r193_z / $(2)) % $(32)) * $(2)) + (r193_z % $(2))), dtype=tl.bfloat16) + tl.load($(candidate_vselect_backward_1_ptr) + ((((r193_z / $(64)) % $(128)) * $(64)) + (((r193_z / $(2)) % $(32)) * $(2)) + (r193_z % $(2))), dtype=tl.bfloat16))
    r193_value = r193_value.to(tl.bfloat16)
    r193_value = tl.broadcast_to(r193_value, [$(rows)])
    tl.store($(candidate_vadd_20_ptr) + r193_z, r193_value)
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
    (write : rows ≤ limits "candidate_vadd_20")
    (bound0 : 8192 ≤ limits "candidate_vselect_backward")
    (bound1 : 8192 ≤ limits "candidate_vselect_backward_1") :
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
    (input0 : ZeroMemory s "candidate_vselect_backward" 8192)
    (input1 : ZeroMemory s "candidate_vselect_backward_1" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vadd_20" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vadd_20" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 128) * 64) + (((i / 2) % 32) * 2) + (i % 2))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 64) % 128) * 64) + (((i / 2) % 32) * 2) + (i % 2))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vselect_backward" 8192)
    (input1 : ZeroMemory s "candidate_vselect_backward_1" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_20" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage976

namespace Stage981

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 981).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_45_ptr : RegionName := "candidate_vmul_45"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  let candidate_vadd_21_ptr : RegionName := "candidate_vadd_21"
  triton {
    r194_z = tl.arange($(rows))
    r194_value = (tl.load($(candidate_vmul_45_ptr) + ((((r194_z / $(64)) % $(128)) * $(64)) + (r194_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vadd_20_ptr) + ((((r194_z / $(64)) % $(128)) * $(64)) + (((((((r194_z / $(64)) % $(128)) * $(64)) + (r194_z % $(64))) / $(2)) % $(32)) * $(2)) + (((((r194_z / $(64)) % $(128)) * $(64)) + (r194_z % $(64))) % $(2))), dtype=tl.bfloat16))
    r194_value = r194_value.to(tl.bfloat16)
    r194_value = tl.broadcast_to(r194_value, [$(rows)])
    tl.store($(candidate_vadd_21_ptr) + r194_z, r194_value)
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
    (write : rows ≤ limits "candidate_vadd_21")
    (bound0 : 8192 ≤ limits "candidate_vmul_45")
    (bound1 : 8192 ≤ limits "candidate_vadd_20") :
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
    (input0 : ZeroMemory s "candidate_vmul_45" 8192)
    (input1 : ZeroMemory s "candidate_vadd_20" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vadd_21" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vadd_21" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 64) % 128) * 64) + (i % 64))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 64) % 128) * 64) + (((((((i / 64) % 128) * 64) + (i % 64)) / 2) % 32) * 2) + (((((i / 64) % 128) * 64) + (i % 64)) % 2))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_45" 8192)
    (input1 : ZeroMemory s "candidate_vadd_20" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_21" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage981

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjoint
