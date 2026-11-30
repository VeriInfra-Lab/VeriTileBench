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

namespace Stage839

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_18 : RegionName := "candidate_vadd_18"
  let candidate_vslice_backward_11 : RegionName := "candidate_vslice_backward_11"
  triton {
    r164_z = tl.arange($(rows))
    r164_value = tl.where((((r164_z % $(64)) >= $(1)) & ((r164_z % $(64)) < $(64)) & (((r164_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_18) + ((((r164_z / $(8192)) % $(8)) * $(4096)) + (((r164_z / $(64)) % $(128)) * $(32)) + ((((r164_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r164_value = r164_value.to(tl.bfloat16)
    r164_value = tl.broadcast_to(r164_value, [$(rows)])
    tl.store($(candidate_vslice_backward_11) + r164_z, r164_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 839).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_11") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vadd_18" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_18" 32768) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_11" rows := by
  intro i live
  have size : i < 65536 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_11" _ _ i live]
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
    (left : ZeroMemory s "candidate_vadd_18" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_11" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest 65536 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage839

namespace Stage844

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_19 : RegionName := "candidate_vadd_19"
  let candidate_vslice_backward_12 : RegionName := "candidate_vslice_backward_12"
  triton {
    r165_z = tl.arange($(rows))
    r165_value = tl.where((((r165_z % $(64)) >= $(0)) & ((r165_z % $(64)) < $(64)) & (((r165_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_19) + ((((r165_z / $(8192)) % $(8)) * $(4096)) + (((r165_z / $(64)) % $(128)) * $(32)) + ((((r165_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r165_value = r165_value.to(tl.bfloat16)
    r165_value = tl.broadcast_to(r165_value, [$(rows)])
    tl.store($(candidate_vslice_backward_12) + r165_z, r165_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 844).take 5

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
    (fit : rows ≤ limits "candidate_vslice_backward_12") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vadd_19" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_19" 32768) :
    ZeroMemory (evaluate rest rows s).val "candidate_vslice_backward_12" rows := by
  intro i live
  have size : i < 65536 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vslice_backward_12" _ _ i live]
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
    (left : ZeroMemory s "candidate_vadd_19" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vslice_backward_12" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest 65536 s (Nat.le_refl _) left⟩

#axiomsClean execute
end Stage844

namespace Stage849

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vslice_backward_11 : RegionName := "candidate_vslice_backward_11"
  let candidate_vslice_backward_12 : RegionName := "candidate_vslice_backward_12"
  let candidate_vadd_21 : RegionName := "candidate_vadd_21"
  triton {
    r166_z = tl.arange($(rows))
    r166_value = (tl.load($(candidate_vslice_backward_11) + ((((r166_z / $(8192)) % $(8)) * $(8192)) + (((r166_z / $(64)) % $(128)) * $(64)) + (r166_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_12) + ((((r166_z / $(8192)) % $(8)) * $(8192)) + (((r166_z / $(64)) % $(128)) * $(64)) + (r166_z % $(64))), dtype=tl.bfloat16))
    r166_value = r166_value.to(tl.bfloat16)
    r166_value = tl.broadcast_to(r166_value, [$(rows)])
    tl.store($(candidate_vadd_21) + r166_z, r166_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 849).take 5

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
    (fit : rows ≤ limits "candidate_vadd_21") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 65536 ≤ limits "candidate_vslice_backward_11" := by decide +kernel
  have cap1 : 65536 ≤ limits "candidate_vslice_backward_12" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vslice_backward_11" 65536)
    (right : ZeroMemory s "candidate_vslice_backward_12" 65536) :
    ZeroMemory (evaluate rest rows s).val "candidate_vadd_21" rows := by
  intro i live
  have size : i < 65536 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vadd_21" _ _ i live]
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
    (left : ZeroMemory s "candidate_vslice_backward_11" 65536)
    (right : ZeroMemory s "candidate_vslice_backward_12" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_21" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest 65536 s (Nat.le_refl _) left right⟩

#axiomsClean execute
end Stage849

namespace Stage854

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14 : RegionName := "candidate_vadd_14"
  let candidate_vadd_21 : RegionName := "candidate_vadd_21"
  let candidate_vcat_9 : RegionName := "candidate_vcat_9"
  triton {
    r167_z = tl.arange($(rows))
    r167_value = tl.where((r167_z % $(256)) < $(192), tl.load($(candidate_vadd_14) + ((((((((r167_z / $(256)) % $(128)) * $(1536)) + (((r167_z / $(32768)) % $(8)) * $(192)) + ((r167_z % $(256)) - $(0))) / $(1536)) % $(128)) * $(2048)) + (((((((r167_z / $(256)) % $(128)) * $(1536)) + (((r167_z / $(32768)) % $(8)) * $(192)) + ((r167_z % $(256)) - $(0))) / $(192)) % $(8)) * $(256)) + (((((r167_z / $(256)) % $(128)) * $(1536)) + (((r167_z / $(32768)) % $(8)) * $(192)) + ((r167_z % $(256)) - $(0))) % $(192))), dtype=tl.bfloat16), tl.load($(candidate_vadd_21) + ((((r167_z / $(32768)) % $(8)) * $(8192)) + (((r167_z / $(256)) % $(128)) * $(64)) + (((r167_z % $(256)) - $(192)) % $(64))), dtype=tl.bfloat16))
    r167_value = r167_value.to(tl.bfloat16)
    r167_value = tl.broadcast_to(r167_value, [$(rows)])
    tl.store($(candidate_vcat_9) + r167_z, r167_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 854).take 5

private theorem source : (code 262144).surfaceBody = chunk := rfl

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
    (fit : rows ≤ limits "candidate_vcat_9") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 262144 ≤ limits "candidate_vadd_14" := by decide +kernel
  have cap1 : 65536 ≤ limits "candidate_vadd_21" := by decide +kernel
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : rows ≤ 262144)
    (left : ZeroMemory s "candidate_vadd_14" 262144)
    (right : ZeroMemory s "candidate_vadd_21" 65536) :
    ZeroMemory (evaluate rest rows s).val "candidate_vcat_9" rows := by
  intro i live
  have size : i < 262144 := live.trans_le fit
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_9" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  let flat := i / 256 % 128 * 1536 + i / 32768 % 8 * 192 + i % 256
  obtain ⟨signLeft, observedLeft⟩ :=
    left (flat / 1536 % 128 * 2048 + flat / 192 % 8 * 256 + flat % 192) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 32768) % 8) * 8192) + (((i / 256) % 128) * 64) + (((i % 256) - 192) % 64)) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · rw [observedRight, read_bf]
    exact ⟨signRight, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_14" 262144)
    (right : ZeroMemory s "candidate_vadd_21" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vcat_9" 262144 := by
  let ran := evaluate rest 262144 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 262144 s (by decide +kernel)⟩ source,
    words rest 262144 s (Nat.le_refl _) left right⟩

#axiomsClean execute
end Stage854

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryAdjoint
