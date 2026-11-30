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

namespace Stage1045

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_21 : RegionName := "candidate_vadd_21"
  let candidate_vslice_backward_2 : RegionName := "candidate_vslice_backward_2"
  triton {
    r207_z = tl.arange($(rows))
    r207_value = tl.where((((r207_z % $(64)) >= $(1)) & ((r207_z % $(64)) < $(64)) & (((r207_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_21) + ((((r207_z / $(8192)) % $(8)) * $(4096)) + (((r207_z / $(64)) % $(128)) * $(32)) + ((((r207_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r207_value = r207_value.to(tl.bfloat16)
    r207_value = tl.broadcast_to(r207_value, [$(rows)])
    tl.store($(candidate_vslice_backward_2) + r207_z, r207_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1045).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_2") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vadd_21" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 65536)
    (left : ZeroMemory s "candidate_vadd_21" 32768) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_2" rows := by
  intro i live
  have size : i < 65536 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_2" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 8192) % 8) * 4096) + (((i / 64) % 128) * 32) + ((((i % 64) - 1) / 2) % 32)) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [AdjointModel.literal_zero, AdjointModel.narrow, GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_21" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_2" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest 65536 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage1045

namespace Stage1050

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_22 : RegionName := "candidate_vadd_22"
  let candidate_vslice_backward_3 : RegionName := "candidate_vslice_backward_3"
  triton {
    r208_z = tl.arange($(rows))
    r208_value = tl.where((((r208_z % $(64)) >= $(0)) & ((r208_z % $(64)) < $(64)) & (((r208_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_22) + ((((r208_z / $(8192)) % $(8)) * $(4096)) + (((r208_z / $(64)) % $(128)) * $(32)) + ((((r208_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r208_value = r208_value.to(tl.bfloat16)
    r208_value = tl.broadcast_to(r208_value, [$(rows)])
    tl.store($(candidate_vslice_backward_3) + r208_z, r208_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1050).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_3") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vadd_22" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 65536)
    (left : ZeroMemory s "candidate_vadd_22" 32768) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_3" rows := by
  intro i live
  have size : i < 65536 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_3" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 8192) % 8) * 4096) + (((i / 64) % 128) * 32) + (((i % 64) / 2) % 32)) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [AdjointModel.literal_zero, AdjointModel.narrow, GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_22" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_3" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest 65536 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage1050

namespace Stage1055

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_2 : RegionName := "candidate_vslice_backward_2"
  let candidate_vslice_backward_3 : RegionName := "candidate_vslice_backward_3"
  let candidate_vadd_24 : RegionName := "candidate_vadd_24"
  triton {
    r209_z = tl.arange($(rows))
    r209_value = (tl.load($(candidate_vslice_backward_2) + ((((r209_z / $(8192)) % $(8)) * $(8192)) + (((r209_z / $(64)) % $(128)) * $(64)) + (r209_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_3) + ((((r209_z / $(8192)) % $(8)) * $(8192)) + (((r209_z / $(64)) % $(128)) * $(64)) + (r209_z % $(64))), dtype=tl.bfloat16))
    r209_value = r209_value.to(tl.bfloat16)
    r209_value = tl.broadcast_to(r209_value, [$(rows)])
    tl.store($(candidate_vadd_24) + r209_z, r209_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1055).take 5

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
    (fit : rows ≤ limits "candidate_vadd_24") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 65536 ≤ limits "candidate_vslice_backward_2" := by decide +kernel
  have cap1 : 65536 ≤ limits "candidate_vslice_backward_3" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 65536)
    (left : ZeroMemory s "candidate_vslice_backward_2" 65536)
    (right : ZeroMemory s "candidate_vslice_backward_3" 65536) :
    ZeroMemory (evaluate rest rows s).val "candidate_vadd_24" rows := by
  intro i live
  have size : i < 65536 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_24" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 8192) % 8) * 8192) + (((i / 64) % 128) * 64) + (i % 64)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 8192) % 8) * 8192) + (((i / 64) % 128) * 64) + (i % 64)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vslice_backward_2" 65536)
    (right : ZeroMemory s "candidate_vslice_backward_3" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_24" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest 65536 s (Nat.le_refl _) left right⟩

#axiomsClean execute
end Stage1055

namespace Stage1060

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_11 : RegionName := "candidate_vcat_11"
  let candidate_vadd_24 : RegionName := "candidate_vadd_24"
  let candidate_vcat_15 : RegionName := "candidate_vcat_15"
  triton {
    r210_z = tl.arange($(rows))
    r210_value = tl.where((r210_z % $(192)) < $(128), tl.load($(candidate_vcat_11) + ((((((((r210_z / $(192)) % $(128)) * $(1024)) + (((r210_z / $(24576)) % $(8)) * $(128)) + ((r210_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r210_z / $(192)) % $(128)) * $(1024)) + (((r210_z / $(24576)) % $(8)) * $(128)) + ((r210_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r210_z / $(192)) % $(128)) * $(1024)) + (((r210_z / $(24576)) % $(8)) * $(128)) + ((r210_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vadd_24) + ((((r210_z / $(24576)) % $(8)) * $(8192)) + (((r210_z / $(192)) % $(128)) * $(64)) + (((r210_z % $(192)) - $(128)) % $(64))), dtype=tl.bfloat16))
    r210_value = r210_value.to(tl.bfloat16)
    r210_value = tl.broadcast_to(r210_value, [$(rows)])
    tl.store($(candidate_vcat_15) + r210_z, r210_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1060).take 5

private theorem source : (code 196608).surfaceBody = chunk := rfl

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
    (fit : rows ≤ limits "candidate_vcat_15") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 196608 ≤ limits "candidate_vcat_11" := by decide +kernel
  have cap1 : 65536 ≤ limits "candidate_vadd_24" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 196608)
    (left : ZeroMemory s "candidate_vcat_11" 196608)
    (right : ZeroMemory s "candidate_vadd_24" 65536) :
    ZeroMemory (evaluate rest rows s).val "candidate_vcat_15" rows := by
  intro i live
  have size : i < 196608 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_15" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  let flat := i / 192 % 128 * 1024 + i / 24576 % 8 * 128 + i % 192
  obtain ⟨signLeft, observedLeft⟩ :=
    left (flat / 1024 % 128 * 1536 + flat / 128 % 8 * 192 + flat % 128) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 24576) % 8) * 8192) + (((i / 192) % 128) * 64) + (((i % 192) - 128) % 64)) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · rw [observedRight, read_bf]
    exact ⟨signRight, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vcat_11" 196608)
    (right : ZeroMemory s "candidate_vadd_24" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vcat_15" 196608 := by
  let ran := evaluate rest 196608 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 196608 s (by decide +kernel)⟩ source,
    words rest 196608 s (Nat.le_refl _) left right⟩

#axiomsClean execute
end Stage1060

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
