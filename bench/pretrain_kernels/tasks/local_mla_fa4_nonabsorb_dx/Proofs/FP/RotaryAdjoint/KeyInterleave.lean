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

namespace Stage627

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 627).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  let candidate_vslice_backward_6_ptr : RegionName := "candidate_vslice_backward_6"
  triton {
    r122_z = tl.arange($(rows))
    r122_value = tl.where((((r122_z % $(64)) >= $(1)) & ((r122_z % $(64)) < $(64)) & (((r122_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_12_ptr) + ((((r122_z / $(8192)) % $(2)) * $(4096)) + (((r122_z / $(64)) % $(128)) * $(32)) + ((((r122_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r122_value = r122_value.to(tl.bfloat16)
    r122_value = tl.broadcast_to(r122_value, [$(rows)])
    tl.store($(candidate_vslice_backward_6_ptr) + r122_z, r122_value)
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
    (write : rows ≤ limits "candidate_vslice_backward_6")
    (bound0 : 8192 ≤ limits "candidate_vadd_12") :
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
    (input0 : ZeroMemory s "candidate_vadd_12" 8192) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vslice_backward_6" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vslice_backward_6" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 8192) % 2) * 4096) + (((i / 64) % 128) * 32) + ((((i % 64) - 1) / 2) % 32))) (by omega)
    erw [cell, read_bf]
    exact ⟨sign, rfl⟩
  all_goals exact ⟨Bool.false, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vadd_12" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_6" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage627

namespace Stage632

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 632).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  let candidate_vslice_backward_7_ptr : RegionName := "candidate_vslice_backward_7"
  triton {
    r123_z = tl.arange($(rows))
    r123_value = tl.where((((r123_z % $(64)) >= $(0)) & ((r123_z % $(64)) < $(64)) & (((r123_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_13_ptr) + ((((r123_z / $(8192)) % $(2)) * $(4096)) + (((r123_z / $(64)) % $(128)) * $(32)) + ((((r123_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r123_value = r123_value.to(tl.bfloat16)
    r123_value = tl.broadcast_to(r123_value, [$(rows)])
    tl.store($(candidate_vslice_backward_7_ptr) + r123_z, r123_value)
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
    (write : rows ≤ limits "candidate_vslice_backward_7")
    (bound0 : 8192 ≤ limits "candidate_vadd_13") :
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
    (input0 : ZeroMemory s "candidate_vadd_13" 8192) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vslice_backward_7" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vslice_backward_7" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 8192) % 2) * 4096) + (((i / 64) % 128) * 32) + ((((i % 64) - 0) / 2) % 32))) (by omega)
    erw [cell, read_bf]
    exact ⟨sign, rfl⟩
  all_goals exact ⟨Bool.false, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vadd_13" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_7" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage632

namespace Stage637

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 637).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_6_ptr : RegionName := "candidate_vslice_backward_6"
  let candidate_vslice_backward_7_ptr : RegionName := "candidate_vslice_backward_7"
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  triton {
    r124_z = tl.arange($(rows))
    r124_value = (tl.load($(candidate_vslice_backward_6_ptr) + ((((r124_z / $(8192)) % $(2)) * $(8192)) + (((r124_z / $(64)) % $(128)) * $(64)) + (r124_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_7_ptr) + ((((r124_z / $(8192)) % $(2)) * $(8192)) + (((r124_z / $(64)) % $(128)) * $(64)) + (r124_z % $(64))), dtype=tl.bfloat16))
    r124_value = r124_value.to(tl.bfloat16)
    r124_value = tl.broadcast_to(r124_value, [$(rows)])
    tl.store($(candidate_vadd_16_ptr) + r124_z, r124_value)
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
    (write : rows ≤ limits "candidate_vadd_16")
    (bound0 : 16384 ≤ limits "candidate_vslice_backward_6")
    (bound1 : 16384 ≤ limits "candidate_vslice_backward_7") :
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
    (input0 : ZeroMemory s "candidate_vslice_backward_6" 16384)
    (input1 : ZeroMemory s "candidate_vslice_backward_7" 16384) :
    ZeroMemory (evaluate rest 16384 s).val "candidate_vadd_16" 16384 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 16384 "candidate_vadd_16" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate, typed_zero, typed_one]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 8192) % 2) * 8192) + (((i / 64) % 128) * 64) + (i % 64))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 8192) % 2) * 8192) + (((i / 64) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vslice_backward_6" 16384)
    (input1 : ZeroMemory s "candidate_vslice_backward_7" 16384) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_16" 16384 := by
  let ran := evaluate rest 16384 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 16384 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage637

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.RotaryAdjoint
