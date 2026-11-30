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

namespace Stage1015

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_47 : RegionName := "candidate_vmul_47"
  let candidate_vmul_48 : RegionName := "candidate_vmul_48"
  let candidate_vadd_21 : RegionName := "candidate_vadd_21"
  triton {
    r201_z = tl.arange($(rows))
    r201_value = (tl.load($(candidate_vmul_47) + ((((r201_z / $(4096)) % $(8)) * $(4096)) + (((r201_z / $(32)) % $(128)) * $(32)) + (r201_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_48) + ((((r201_z / $(4096)) % $(8)) * $(4096)) + (((r201_z / $(32)) % $(128)) * $(32)) + (r201_z % $(32))), dtype=tl.bfloat16))
    r201_value = r201_value.to(tl.bfloat16)
    r201_value = tl.broadcast_to(r201_value, [$(rows)])
    tl.store($(candidate_vadd_21) + r201_z, r201_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1015).take 5

private theorem source : (code 32768).surfaceBody = chunk := rfl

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
  have cap0 : 32768 ≤ limits "candidate_vmul_47" := by decide +kernel
  have cap1 : 32768 ≤ limits "candidate_vmul_48" := by decide +kernel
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

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_47" 32768)
    (right : ZeroMemory s "candidate_vmul_48" 32768) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vadd_21" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vadd_21" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_47" 32768)
    (right : ZeroMemory s "candidate_vmul_48" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_21" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1015

namespace Stage1020

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_11 : RegionName := "candidate_vcat_11"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_49 : RegionName := "candidate_vmul_49"
  triton {
    r202_z = tl.arange($(rows))
    r202_value = (tl.load($(candidate_vcat_11) + ((((r202_z / $(32)) % $(128)) * $(1536)) + (((r202_z / $(4096)) % $(8)) * $(192)) + (r202_z % $(32)) + $(128)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r202_z / $(32)) % $(128)) * $(64)) + (r202_z % $(32))), dtype=tl.bfloat16))
    r202_value = r202_value.to(tl.bfloat16)
    r202_value = tl.broadcast_to(r202_value, [$(rows)])
    tl.store($(candidate_vmul_49) + r202_z, r202_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1020).take 5

private theorem source : (code 32768).surfaceBody = chunk := rfl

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
    (fit : rows ≤ limits "candidate_vmul_49") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 196608 ≤ limits "candidate_vcat_11" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_14" := by decide +kernel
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

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vcat_11" 196608)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_49" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_49" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 128) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vcat_11" 196608)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_49" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1020

namespace Stage1025

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_46 : RegionName := "candidate_vmul_46"
  let candidate_vmul_49 : RegionName := "candidate_vmul_49"
  let candidate_vadd_22 : RegionName := "candidate_vadd_22"
  triton {
    r203_z = tl.arange($(rows))
    r203_value = (tl.load($(candidate_vmul_46) + ((((r203_z / $(4096)) % $(8)) * $(4096)) + (((r203_z / $(32)) % $(128)) * $(32)) + (r203_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_49) + ((((r203_z / $(4096)) % $(8)) * $(4096)) + (((r203_z / $(32)) % $(128)) * $(32)) + (r203_z % $(32))), dtype=tl.bfloat16))
    r203_value = r203_value.to(tl.bfloat16)
    r203_value = tl.broadcast_to(r203_value, [$(rows)])
    tl.store($(candidate_vadd_22) + r203_z, r203_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1025).take 5

private theorem source : (code 32768).surfaceBody = chunk := rfl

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
    (fit : rows ≤ limits "candidate_vadd_22") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vmul_46" := by decide +kernel
  have cap1 : 32768 ≤ limits "candidate_vmul_49" := by decide +kernel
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

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_46" 32768)
    (right : ZeroMemory s "candidate_vmul_49" 32768) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vadd_22" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vadd_22" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_46" 32768)
    (right : ZeroMemory s "candidate_vmul_49" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_22" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1025

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
