import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint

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

open local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine (machine bf16_negate bf16_add bf16_mul typed_zero)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices


open VeriTile.Triton.FP.NonAbsorbWideScore (mapped_literals one16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.PermutePair (store32)
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

private theorem typed_one (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).cast p .real .bf16 ((machine rest).literal p .real 1.0) = store16 one16 := by
  have literal : (machine rest).literal p .real 1.0 = store32 one32 :=
    (mapped_literals (local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine.profile rest) p).2.2.1
  rw [literal]
  change store16 (FP.cast .bf16 .ieeeValue one32) = _
  exact congrArg store16 (by decide +kernel)

private abbrev limits := BufferBounds.bounds

namespace Stage572

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 572).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  triton {
    r111_z = tl.arange($(rows))
    r111_value = (tl.load($(candidate_vneg_ptr) + ((((r111_z / $(4096)) % $(2)) * $(4096)) + (((r111_z / $(32)) % $(128)) * $(32)) + (r111_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r111_value = r111_value.to(tl.bfloat16)
    r111_value = tl.broadcast_to(r111_value, [$(rows)])
    tl.store($(candidate_vmul_25_ptr) + r111_z, r111_value)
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
    (write : rows ≤ limits "candidate_vmul_25")
    (bound0 : 8192 ≤ limits "candidate_vneg") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vmul_25" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vmul_25" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 4096) % 2) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  rw [cell0]
  simp only [read_bf]
  have finite : plus16.decode = .finite Bool.false 0 := by decide +kernel
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0)
    ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_25" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage572

namespace Stage577

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 577).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  let candidate_vmul_25_ptr : RegionName := "candidate_vmul_25"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  triton {
    r112_z = tl.arange($(rows))
    r112_value = (tl.load($(candidate_vmul_24_ptr) + ((((r112_z / $(4096)) % $(2)) * $(4096)) + (((r112_z / $(32)) % $(128)) * $(32)) + (r112_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_25_ptr) + ((((r112_z / $(4096)) % $(2)) * $(4096)) + (((r112_z / $(32)) % $(128)) * $(32)) + (r112_z % $(32))), dtype=tl.bfloat16))
    r112_value = r112_value.to(tl.bfloat16)
    r112_value = tl.broadcast_to(r112_value, [$(rows)])
    tl.store($(candidate_vadd_12_ptr) + r112_z, r112_value)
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
    (write : rows ≤ limits "candidate_vadd_12")
    (bound0 : 8192 ≤ limits "candidate_vmul_24")
    (bound1 : 8192 ≤ limits "candidate_vmul_25") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_24" 8192)
    (input1 : ZeroMemory s "candidate_vmul_25" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vadd_12" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vadd_12" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 4096) % 2) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 4096) % 2) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_24" 8192)
    (input1 : ZeroMemory s "candidate_vmul_25" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_12" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage577

namespace Stage582

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 582).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vmul_26_ptr : RegionName := "candidate_vmul_26"
  triton {
    r113_z = tl.arange($(rows))
    r113_value = (tl.load($(candidate_vsum_1_ptr) + ((((r113_z / $(4096)) % $(2)) * $(8192)) + (((r113_z / $(32)) % $(128)) * $(64)) + (r113_z % $(32))), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r113_value = r113_value.to(tl.bfloat16)
    r113_value = tl.broadcast_to(r113_value, [$(rows)])
    tl.store($(candidate_vmul_26_ptr) + r113_z, r113_value)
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
    (write : rows ≤ limits "candidate_vmul_26")
    (bound0 : 16384 ≤ limits "candidate_vsum_1") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_1" 16384) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vmul_26" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vmul_26" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 4096) % 2) * 8192) + (((i / 32) % 128) * 64) + (i % 32))) (by omega)
  rw [cell0]
  simp only [read_bf]
  try rw [typed_one]
  have finite : one16.decode = .finite Bool.false 1 := by decide +kernel
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0)
    ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vsum_1" 16384) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_26" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage582

namespace Stage587

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 587).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_23_ptr : RegionName := "candidate_vmul_23"
  let candidate_vmul_26_ptr : RegionName := "candidate_vmul_26"
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  triton {
    r114_z = tl.arange($(rows))
    r114_value = (tl.load($(candidate_vmul_23_ptr) + ((((r114_z / $(4096)) % $(2)) * $(4096)) + (((r114_z / $(32)) % $(128)) * $(32)) + (r114_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_26_ptr) + ((((r114_z / $(4096)) % $(2)) * $(4096)) + (((r114_z / $(32)) % $(128)) * $(32)) + (r114_z % $(32))), dtype=tl.bfloat16))
    r114_value = r114_value.to(tl.bfloat16)
    r114_value = tl.broadcast_to(r114_value, [$(rows)])
    tl.store($(candidate_vadd_13_ptr) + r114_z, r114_value)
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
    (write : rows ≤ limits "candidate_vadd_13")
    (bound0 : 8192 ≤ limits "candidate_vmul_23")
    (bound1 : 8192 ≤ limits "candidate_vmul_26") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_23" 8192)
    (input1 : ZeroMemory s "candidate_vmul_26" 8192) :
    ZeroMemory (evaluate rest 8192 s).val "candidate_vadd_13" 8192 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 8192 "candidate_vadd_13" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 4096) % 2) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 4096) % 2) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_23" 8192)
    (input1 : ZeroMemory s "candidate_vmul_26" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_13" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage587

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint
