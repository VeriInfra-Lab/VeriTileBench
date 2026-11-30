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

namespace Stage789

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14 : RegionName := "candidate_vadd_14"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_31 : RegionName := "candidate_vmul_31"
  triton {
    r154_z = tl.arange($(rows))
    r154_value = (tl.load($(candidate_vadd_14) + ((((r154_z / $(32)) % $(128)) * $(2048)) + (((r154_z / $(4096)) % $(8)) * $(256)) + (r154_z % $(32)) + $(224)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r154_z / $(32)) % $(128)) * $(64)) + (r154_z % $(32))), dtype=tl.bfloat16))
    r154_value = r154_value.to(tl.bfloat16)
    r154_value = tl.broadcast_to(r154_value, [$(rows)])
    tl.store($(candidate_vmul_31) + r154_z, r154_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 789).take 5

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
    (fit : rows ≤ limits "candidate_vmul_31") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 262144 ≤ limits "candidate_vadd_14" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_14" 262144)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_31" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_31" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 2048) + (((i / 4096) % 8) * 256) + (i % 32) + 224) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_14" 262144)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_31" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage789

namespace Stage794

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14 : RegionName := "candidate_vadd_14"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_32 : RegionName := "candidate_vmul_32"
  triton {
    r155_z = tl.arange($(rows))
    r155_value = (tl.load($(candidate_vadd_14) + ((((r155_z / $(32)) % $(128)) * $(2048)) + (((r155_z / $(4096)) % $(8)) * $(256)) + (r155_z % $(32)) + $(224)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r155_z / $(32)) % $(128)) * $(64)) + (r155_z % $(32))), dtype=tl.bfloat16))
    r155_value = r155_value.to(tl.bfloat16)
    r155_value = tl.broadcast_to(r155_value, [$(rows)])
    tl.store($(candidate_vmul_32) + r155_z, r155_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 794).take 5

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
    (fit : rows ≤ limits "candidate_vmul_32") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 262144 ≤ limits "candidate_vadd_14" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_14" 262144)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_32" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_32" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 2048) + (((i / 4096) % 8) * 256) + (i % 32) + 224) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_14" 262144)
    (right : FiniteMemory s "candidate_vto_copy_14" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_32" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage794

namespace Stage799

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14 : RegionName := "candidate_vadd_14"
  let candidate_vneg_1 : RegionName := "candidate_vneg_1"
  triton {
    r156_z = tl.arange($(rows))
    r156_value = -tl.load($(candidate_vadd_14) + ((((r156_z / $(32)) % $(128)) * $(2048)) + (((r156_z / $(4096)) % $(8)) * $(256)) + (r156_z % $(32)) + $(192)), dtype=tl.bfloat16)
    r156_value = r156_value.to(tl.bfloat16)
    r156_value = tl.broadcast_to(r156_value, [$(rows)])
    tl.store($(candidate_vneg_1) + r156_z, r156_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 799).take 5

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
    (fit : rows ≤ limits "candidate_vneg_1") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 262144 ≤ limits "candidate_vadd_14" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vadd_14" 262144) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vneg_1" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vneg_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 2048) + (((i / 4096) % 8) * 256) + (i % 32) + 192) (by omega)
  rw [observedLeft]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := ZeroWords.negate
    (x := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vadd_14" 262144) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_1" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left⟩

#axiomsClean execute
end Stage799

namespace Stage804

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_1 : RegionName := "candidate_vneg_1"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_33 : RegionName := "candidate_vmul_33"
  triton {
    r157_z = tl.arange($(rows))
    r157_value = (tl.load($(candidate_vneg_1) + ((((r157_z / $(4096)) % $(8)) * $(4096)) + (((r157_z / $(32)) % $(128)) * $(32)) + (r157_z % $(32))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r157_z / $(32)) % $(128)) * $(64)) + (r157_z % $(32))), dtype=tl.bfloat16))
    r157_value = r157_value.to(tl.bfloat16)
    r157_value = tl.broadcast_to(r157_value, [$(rows)])
    tl.store($(candidate_vmul_33) + r157_z, r157_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 804).take 5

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
    (fit : rows ≤ limits "candidate_vmul_33") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vneg_1" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vneg_1" 32768)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_33" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_33" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 4096) % 8) * 4096) + (((i / 32) % 128) * 32) + (i % 32)) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vneg_1" 32768)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_33" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage804

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryAdjoint
