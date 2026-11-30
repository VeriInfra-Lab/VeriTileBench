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

namespace Stage754

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1 : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_27 : RegionName := "candidate_vmul_27"
  triton {
    r147_z = tl.arange($(rows))
    r147_value = (tl.load($(candidate_vsum_1) + ((((r147_z / $(32)) % $(128)) * $(64)) + (r147_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r147_z / $(32)) % $(128)) * $(64)) + (r147_z % $(32))), dtype=tl.bfloat16))
    r147_value = r147_value.to(tl.bfloat16)
    r147_value = tl.broadcast_to(r147_value, [$(rows)])
    tl.store($(candidate_vmul_27) + r147_z, r147_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 754).take 5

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
    (fit : rows ≤ limits "candidate_vmul_27") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_1" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_15" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vsum_1" 8192)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_27" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_27" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32) + 32) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_1" 8192)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_27" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage754

namespace Stage759

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1 : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_28 : RegionName := "candidate_vmul_28"
  triton {
    r148_z = tl.arange($(rows))
    r148_value = (tl.load($(candidate_vsum_1) + ((((r148_z / $(32)) % $(128)) * $(64)) + (r148_z % $(32)) + $(32)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r148_z / $(32)) % $(128)) * $(64)) + (r148_z % $(32))), dtype=tl.bfloat16))
    r148_value = r148_value.to(tl.bfloat16)
    r148_value = tl.broadcast_to(r148_value, [$(rows)])
    tl.store($(candidate_vmul_28) + r148_z, r148_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 759).take 5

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
    (fit : rows ≤ limits "candidate_vmul_28") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_1" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vsum_1" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_28" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_28" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32) + 32) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_1" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_28" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage759

namespace Stage764

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1 : RegionName := "candidate_vsum_1"
  let candidate_vneg : RegionName := "candidate_vneg"
  triton {
    r149_z = tl.arange($(rows))
    r149_value = -tl.load($(candidate_vsum_1) + ((((r149_z / $(32)) % $(128)) * $(64)) + (r149_z % $(32))), dtype=tl.bfloat16)
    r149_value = r149_value.to(tl.bfloat16)
    r149_value = tl.broadcast_to(r149_value, [$(rows)])
    tl.store($(candidate_vneg) + r149_z, r149_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 764).take 5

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
    (fit : rows ≤ limits "candidate_vneg") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_1" := by decide +kernel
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

private theorem words (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_1" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vneg" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vneg" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := ZeroWords.negate
    (x := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_1" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left⟩

#axiomsClean execute
end Stage764

namespace Stage769

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg : RegionName := "candidate_vneg"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_29 : RegionName := "candidate_vmul_29"
  triton {
    r150_z = tl.arange($(rows))
    r150_value = (tl.load($(candidate_vneg) + ((((r150_z / $(32)) % $(128)) * $(32)) + (r150_z % $(32))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r150_z / $(32)) % $(128)) * $(64)) + (r150_z % $(32))), dtype=tl.bfloat16))
    r150_value = r150_value.to(tl.bfloat16)
    r150_value = tl.broadcast_to(r150_value, [$(rows)])
    tl.store($(candidate_vmul_29) + r150_z, r150_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 769).take 5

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
    (fit : rows ≤ limits "candidate_vmul_29") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vneg" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vto_copy_15" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vneg" 4096)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_29" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_29" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vneg" 4096)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_29" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage769

namespace Stage774

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_28 : RegionName := "candidate_vmul_28"
  let candidate_vmul_29 : RegionName := "candidate_vmul_29"
  let candidate_vadd_16 : RegionName := "candidate_vadd_16"
  triton {
    r151_z = tl.arange($(rows))
    r151_value = (tl.load($(candidate_vmul_28) + ((((r151_z / $(32)) % $(128)) * $(32)) + (r151_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_29) + ((((r151_z / $(32)) % $(128)) * $(32)) + (r151_z % $(32))), dtype=tl.bfloat16))
    r151_value = r151_value.to(tl.bfloat16)
    r151_value = tl.broadcast_to(r151_value, [$(rows)])
    tl.store($(candidate_vadd_16) + r151_z, r151_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 774).take 5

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
    (fit : rows ≤ limits "candidate_vadd_16") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vmul_28" := by decide +kernel
  have cap1 : 4096 ≤ limits "candidate_vmul_29" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vmul_28" 4096)
    (right : ZeroMemory s "candidate_vmul_29" 4096) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vadd_16" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vadd_16" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_28" 4096)
    (right : ZeroMemory s "candidate_vmul_29" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_16" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage774

namespace Stage779

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vsum_1 : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_30 : RegionName := "candidate_vmul_30"
  triton {
    r152_z = tl.arange($(rows))
    r152_value = (tl.load($(candidate_vsum_1) + ((((r152_z / $(32)) % $(128)) * $(64)) + (r152_z % $(32))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r152_z / $(32)) % $(128)) * $(64)) + (r152_z % $(32))), dtype=tl.bfloat16))
    r152_value = r152_value.to(tl.bfloat16)
    r152_value = tl.broadcast_to(r152_value, [$(rows)])
    tl.store($(candidate_vmul_30) + r152_z, r152_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 779).take 5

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
    (fit : rows ≤ limits "candidate_vmul_30") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 8192 ≤ limits "candidate_vsum_1" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vsum_1" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vmul_30" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vmul_30" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vsum_1" 8192)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_30" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage779

namespace Stage784

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_27 : RegionName := "candidate_vmul_27"
  let candidate_vmul_30 : RegionName := "candidate_vmul_30"
  let candidate_vadd_17 : RegionName := "candidate_vadd_17"
  triton {
    r153_z = tl.arange($(rows))
    r153_value = (tl.load($(candidate_vmul_27) + ((((r153_z / $(32)) % $(128)) * $(32)) + (r153_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_30) + ((((r153_z / $(32)) % $(128)) * $(32)) + (r153_z % $(32))), dtype=tl.bfloat16))
    r153_value = r153_value.to(tl.bfloat16)
    r153_value = tl.broadcast_to(r153_value, [$(rows)])
    tl.store($(candidate_vadd_17) + r153_z, r153_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 784).take 5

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
    (fit : rows ≤ limits "candidate_vadd_17") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 4096 ≤ limits "candidate_vmul_27" := by decide +kernel
  have cap1 : 4096 ≤ limits "candidate_vmul_30" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vmul_27" 4096)
    (right : ZeroMemory s "candidate_vmul_30" 4096) :
    ZeroMemory (evaluate rest 4096 s).val "candidate_vadd_17" 4096 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 4096 "candidate_vadd_17" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨signRight, observedRight⟩ := right ((((i / 32) % 128) * 32) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  have zero := ZeroWords.add
    (x := FP.Value.zero .bf16 signLeft) (y := FP.Value.zero .bf16 signRight)
    ⟨signLeft, rfl⟩ ⟨signRight, rfl⟩
  obtain ⟨sign, word⟩ := zero
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vmul_27" 4096)
    (right : ZeroMemory s "candidate_vmul_30" 4096) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_17" 4096 := by
  let ran := evaluate rest 4096 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 4096 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage784

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryAdjoint
