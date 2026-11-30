import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryAdjoint

open local_mla_fa4_absorb_varlen_dx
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

private abbrev limits := WitnessInput.bounds

namespace Stage824

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_16 : RegionName := "candidate_vadd_16"
  let candidate_vslice_backward_9 : RegionName := "candidate_vslice_backward_9"
  triton {
    r161_z = tl.arange($(rows))
    r161_value = tl.where((((r161_z % $(64)) >= $(1)) & ((r161_z % $(64)) < $(64)) & (((r161_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_16) + ((((r161_z / $(64)) % $(128)) * $(32)) + ((((r161_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r161_value = r161_value.to(tl.bfloat16)
    r161_value = tl.broadcast_to(r161_value, [$(rows)])
    tl.store($(candidate_vslice_backward_9) + r161_z, r161_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 824).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_9") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vadd_16" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_16" 4096) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_9" rows := by
  intro i live
  have size : i < 8192 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_9" _ _ i live]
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
    (left : ZeroMemory s "candidate_vadd_16" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_9" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel)⟩ source,
    words rest 8192 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage824

namespace Stage829

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_17 : RegionName := "candidate_vadd_17"
  let candidate_vslice_backward_10 : RegionName := "candidate_vslice_backward_10"
  triton {
    r162_z = tl.arange($(rows))
    r162_value = tl.where((((r162_z % $(64)) >= $(0)) & ((r162_z % $(64)) < $(64)) & (((r162_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_17) + ((((r162_z / $(64)) % $(128)) * $(32)) + ((((r162_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r162_value = r162_value.to(tl.bfloat16)
    r162_value = tl.broadcast_to(r162_value, [$(rows)])
    tl.store($(candidate_vslice_backward_10) + r162_z, r162_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 829).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_10") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vadd_17" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_17" 4096) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_10" rows := by
  intro i live
  have size : i < 8192 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_10" _ _ i live]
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
    (left : ZeroMemory s "candidate_vadd_17" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_10" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel)⟩ source,
    words rest 8192 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage829

namespace Stage834

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_9 : RegionName := "candidate_vslice_backward_9"
  let candidate_vslice_backward_10 : RegionName := "candidate_vslice_backward_10"
  let candidate_vadd_20 : RegionName := "candidate_vadd_20"
  triton {
    r163_z = tl.arange($(rows))
    r163_value = (tl.load($(candidate_vslice_backward_9) + ((((r163_z / $(64)) % $(128)) * $(64)) + (r163_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_10) + ((((r163_z / $(64)) % $(128)) * $(64)) + (r163_z % $(64))), dtype=tl.bfloat16))
    r163_value = r163_value.to(tl.bfloat16)
    r163_value = tl.broadcast_to(r163_value, [$(rows)])
    tl.store($(candidate_vadd_20) + r163_z, r163_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 834).take 5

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
    (fit : rows ≤ limits "candidate_vadd_20") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vslice_backward_9" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vslice_backward_10" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vslice_backward_9" 8192)
    (right : ZeroMemory s "candidate_vslice_backward_10" 8192) :
    ZeroMemory (evaluate rest rows s).val "candidate_vadd_20" rows := by
  intro i live
  have size : i < 8192 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_20" _ _ i live]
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
    (left : ZeroMemory s "candidate_vslice_backward_9" 8192)
    (right : ZeroMemory s "candidate_vslice_backward_10" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_20" 8192 := by
  let ran := evaluate rest 8192 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 8192 s (by decide +kernel)⟩ source,
    words rest 8192 s (Nat.le_refl _) left right⟩

#axiomsClean execute
end Stage834

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryAdjoint
