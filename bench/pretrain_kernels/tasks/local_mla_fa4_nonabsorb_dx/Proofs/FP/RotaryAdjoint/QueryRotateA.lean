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

namespace Stage592

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 592).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  triton {
    r115_z = tl.arange($(rows))
    r115_value = (tl.load($(candidate_vadd_10_ptr) + ((((r115_z / $(32768)) % $(2)) * $(196608)) + (((r115_z / $(32)) % $(128)) * $(1536)) + (((r115_z / $(4096)) % $(8)) * $(192)) + (r115_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r115_value = r115_value.to(tl.bfloat16)
    r115_value = tl.broadcast_to(r115_value, [$(rows)])
    tl.store($(candidate_vmul_27_ptr) + r115_z, r115_value)
  }

private theorem source : (code 65536).surfaceBody = chunk := rfl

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
    (bound0 : 393216 ≤ limits "candidate_vadd_10") :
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
    (input0 : ZeroMemory s "candidate_vadd_10" 393216) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vmul_27" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vmul_27" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 196608) + (((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 160)) (by omega)
  rw [cell0]
  simp only [read_bf]
  have finite : plus16.decode = .finite Bool.false 0 := by decide +kernel
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0)
    ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vadd_10" 393216) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_27" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage592

namespace Stage597

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 597).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vmul_28_ptr : RegionName := "candidate_vmul_28"
  triton {
    r116_z = tl.arange($(rows))
    r116_value = (tl.load($(candidate_vadd_10_ptr) + ((((r116_z / $(32768)) % $(2)) * $(196608)) + (((r116_z / $(32)) % $(128)) * $(1536)) + (((r116_z / $(4096)) % $(8)) * $(192)) + (r116_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r116_value = r116_value.to(tl.bfloat16)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(candidate_vmul_28_ptr) + r116_z, r116_value)
  }

private theorem source : (code 65536).surfaceBody = chunk := rfl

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
    (bound0 : 393216 ≤ limits "candidate_vadd_10") :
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
    (input0 : ZeroMemory s "candidate_vadd_10" 393216) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vmul_28" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vmul_28" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 196608) + (((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 160)) (by omega)
  rw [cell0]
  simp only [read_bf]
  try rw [typed_one]
  have finite : one16.decode = .finite Bool.false 1 := by decide +kernel
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0)
    ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vadd_10" 393216) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_28" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage597

namespace Stage602

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 602).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  triton {
    r117_z = tl.arange($(rows))
    r117_value = -tl.load($(candidate_vadd_10_ptr) + ((((r117_z / $(32768)) % $(2)) * $(196608)) + (((r117_z / $(32)) % $(128)) * $(1536)) + (((r117_z / $(4096)) % $(8)) * $(192)) + (r117_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r117_value = r117_value.to(tl.bfloat16)
    r117_value = tl.broadcast_to(r117_value, [$(rows)])
    tl.store($(candidate_vneg_1_ptr) + r117_z, r117_value)
  }

private theorem source : (code 65536).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vneg_1")
    (bound0 : 393216 ≤ limits "candidate_vadd_10") :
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
    (input0 : ZeroMemory s "candidate_vadd_10" 393216) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vneg_1" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vneg_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 196608) + (((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 128)) (by omega)
  rw [cell0]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.negate (x := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vadd_10" 393216) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_1" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage602

namespace Stage607

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 607).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vmul_29_ptr : RegionName := "candidate_vmul_29"
  triton {
    r118_z = tl.arange($(rows))
    r118_value = (tl.load($(candidate_vneg_1_ptr) + ((((r118_z / $(32768)) % $(2)) * $(32768)) + (((r118_z / $(4096)) % $(8)) * $(4096)) + (((r118_z / $(32)) % $(128)) * $(32)) + (r118_z % $(32))), dtype=tl.bfloat16) * tl.cast(0.0, tl.bfloat16))
    r118_value = r118_value.to(tl.bfloat16)
    r118_value = tl.broadcast_to(r118_value, [$(rows)])
    tl.store($(candidate_vmul_29_ptr) + r118_z, r118_value)
  }

private theorem source : (code 65536).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vmul_29")
    (bound0 : 65536 ≤ limits "candidate_vneg_1") :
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
    (input0 : ZeroMemory s "candidate_vneg_1" 65536) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vmul_29" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vmul_29" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 32768) + (((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  rw [cell0]
  simp only [read_bf]
  have finite : plus16.decode = .finite Bool.false 0 := by decide +kernel
  obtain ⟨sign, out⟩ := (ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0)
    ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg_1" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_29" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage607

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint
