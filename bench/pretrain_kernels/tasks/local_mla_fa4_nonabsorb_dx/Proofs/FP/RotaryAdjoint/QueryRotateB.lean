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

namespace Stage612

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 612).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_28_ptr : RegionName := "candidate_vmul_28"
  let candidate_vmul_29_ptr : RegionName := "candidate_vmul_29"
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  triton {
    r119_z = tl.arange($(rows))
    r119_value = (tl.load($(candidate_vmul_28_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(4096)) % $(8)) * $(4096)) + (((r119_z / $(32)) % $(128)) * $(32)) + (r119_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_29_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(4096)) % $(8)) * $(4096)) + (((r119_z / $(32)) % $(128)) * $(32)) + (r119_z % $(32))), dtype=tl.bfloat16))
    r119_value = r119_value.to(tl.bfloat16)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(candidate_vadd_14_ptr) + r119_z, r119_value)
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
    (write : rows ≤ limits "candidate_vadd_14")
    (bound0 : 65536 ≤ limits "candidate_vmul_28")
    (bound1 : 65536 ≤ limits "candidate_vmul_29") :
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
    (input0 : ZeroMemory s "candidate_vmul_28" 65536)
    (input1 : ZeroMemory s "candidate_vmul_29" 65536) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vadd_14" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vadd_14" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 32768) + (((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 32768) % 2) * 32768) + (((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_28" 65536)
    (input1 : ZeroMemory s "candidate_vmul_29" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_14" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage612

namespace Stage617

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 617).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vmul_30_ptr : RegionName := "candidate_vmul_30"
  triton {
    r120_z = tl.arange($(rows))
    r120_value = (tl.load($(candidate_vadd_10_ptr) + ((((r120_z / $(32768)) % $(2)) * $(196608)) + (((r120_z / $(32)) % $(128)) * $(1536)) + (((r120_z / $(4096)) % $(8)) * $(192)) + (r120_z % $(32)) + $(128)), dtype=tl.bfloat16) * tl.cast(1.0, tl.bfloat16))
    r120_value = r120_value.to(tl.bfloat16)
    r120_value = tl.broadcast_to(r120_value, [$(rows)])
    tl.store($(candidate_vmul_30_ptr) + r120_z, r120_value)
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
    (write : rows ≤ limits "candidate_vmul_30")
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
    ZeroMemory (evaluate rest 65536 s).val "candidate_vmul_30" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vmul_30" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 196608) + (((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 128)) (by omega)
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
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_30" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage617

namespace Stage622

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 622).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_27_ptr : RegionName := "candidate_vmul_27"
  let candidate_vmul_30_ptr : RegionName := "candidate_vmul_30"
  let candidate_vadd_15_ptr : RegionName := "candidate_vadd_15"
  triton {
    r121_z = tl.arange($(rows))
    r121_value = (tl.load($(candidate_vmul_27_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(4096)) % $(8)) * $(4096)) + (((r121_z / $(32)) % $(128)) * $(32)) + (r121_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_30_ptr) + ((((r121_z / $(32768)) % $(2)) * $(32768)) + (((r121_z / $(4096)) % $(8)) * $(4096)) + (((r121_z / $(32)) % $(128)) * $(32)) + (r121_z % $(32))), dtype=tl.bfloat16))
    r121_value = r121_value.to(tl.bfloat16)
    r121_value = tl.broadcast_to(r121_value, [$(rows)])
    tl.store($(candidate_vadd_15_ptr) + r121_z, r121_value)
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
    (write : rows ≤ limits "candidate_vadd_15")
    (bound0 : 65536 ≤ limits "candidate_vmul_27")
    (bound1 : 65536 ≤ limits "candidate_vmul_30") :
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
    (input0 : ZeroMemory s "candidate_vmul_27" 65536)
    (input1 : ZeroMemory s "candidate_vmul_30" 65536) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vadd_15" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vadd_15" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 32768) % 2) * 32768) + (((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 32768) % 2) * 32768) + (((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_27" 65536)
    (input1 : ZeroMemory s "candidate_vmul_30" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_15" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage622

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint
