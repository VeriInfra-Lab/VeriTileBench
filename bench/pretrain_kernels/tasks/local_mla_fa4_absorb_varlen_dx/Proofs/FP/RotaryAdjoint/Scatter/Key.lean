import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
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

namespace Stage1030

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_19 : RegionName := "candidate_vadd_19"
  let candidate_vslice_backward : RegionName := "candidate_vslice_backward"
  triton {
    r204_z = tl.arange($(rows))
    r204_value = tl.where((((r204_z % $(64)) >= $(1)) & ((r204_z % $(64)) < $(64)) & (((r204_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_19) + ((((r204_z / $(64)) % $(128)) * $(32)) + ((((r204_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r204_value = r204_value.to(tl.bfloat16)
    r204_value = tl.broadcast_to(r204_value, [$(rows)])
    tl.store($(candidate_vslice_backward) + r204_z, r204_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1030).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vadd_19" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 8192)
    (left : ZeroMemory s "candidate_vadd_19" 4096) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward" rows := by
  intro i live
  have size : i < 8192 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 64) % 128) * 32) + ((((i % 64) - 1) / 2) % 32)) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [AdjointModel.literal_zero, AdjointModel.narrow, GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_19" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel)⟩ source,
    words rest 8192 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage1030

namespace Stage1035

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_20 : RegionName := "candidate_vadd_20"
  let candidate_vslice_backward_1 : RegionName := "candidate_vslice_backward_1"
  triton {
    r205_z = tl.arange($(rows))
    r205_value = tl.where((((r205_z % $(64)) >= $(0)) & ((r205_z % $(64)) < $(64)) & (((r205_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_20) + ((((r205_z / $(64)) % $(128)) * $(32)) + ((((r205_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r205_value = r205_value.to(tl.bfloat16)
    r205_value = tl.broadcast_to(r205_value, [$(rows)])
    tl.store($(candidate_vslice_backward_1) + r205_z, r205_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1035).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_1") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vadd_20" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 8192)
    (left : ZeroMemory s "candidate_vadd_20" 4096) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_1" rows := by
  intro i live
  have size : i < 8192 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 64) % 128) * 32) + (((i % 64) / 2) % 32)) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [AdjointModel.literal_zero, AdjointModel.narrow, GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_20" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_1" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel)⟩ source,
    words rest 8192 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage1035

namespace Stage1040

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1 : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_23 : RegionName := "candidate_vadd_23"
  triton {
    r206_z = tl.arange($(rows))
    r206_value = (tl.load($(candidate_vslice_backward) + ((((r206_z / $(64)) % $(128)) * $(64)) + (r206_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_1) + ((((r206_z / $(64)) % $(128)) * $(64)) + (r206_z % $(64))), dtype=tl.bfloat16))
    r206_value = r206_value.to(tl.bfloat16)
    r206_value = tl.broadcast_to(r206_value, [$(rows)])
    tl.store($(candidate_vadd_23) + r206_z, r206_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1040).take 5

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
    (fit : rows ≤ limits "candidate_vadd_23") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vslice_backward" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vslice_backward_1" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 8192)
    (left : ZeroMemory s "candidate_vslice_backward" 8192)
    (right : ZeroMemory s "candidate_vslice_backward_1" 8192) :
    ZeroMemory (evaluate rest rows s).val "candidate_vadd_23" rows := by
  intro i live
  have size : i < 8192 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_23" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 64) % 128) * 64) + (i % 64)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 64) % 128) * 64) + (i % 64)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vslice_backward" 8192)
    (right : ZeroMemory s "candidate_vslice_backward_1" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_23" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel)⟩ source,
    words rest 8192 s (Nat.le_refl _) left right⟩

#axiomsClean execute
end Stage1040

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
