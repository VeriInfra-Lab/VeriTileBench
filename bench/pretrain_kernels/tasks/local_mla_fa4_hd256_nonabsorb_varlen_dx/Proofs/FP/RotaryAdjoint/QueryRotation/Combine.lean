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

namespace Stage809

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_32 : RegionName := "candidate_vmul_32"
  let candidate_vmul_33 : RegionName := "candidate_vmul_33"
  let candidate_vadd_18 : RegionName := "candidate_vadd_18"
  triton {
    r158_z = tl.arange($(rows))
    r158_value = (tl.load($(candidate_vmul_32) + ((((r158_z / $(4096)) % $(8)) * $(4096)) + (((r158_z / $(32)) % $(128)) * $(32)) + (r158_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_33) + ((((r158_z / $(4096)) % $(8)) * $(4096)) + (((r158_z / $(32)) % $(128)) * $(32)) + (r158_z % $(32))), dtype=tl.bfloat16))
    r158_value = r158_value.to(tl.bfloat16)
    r158_value = tl.broadcast_to(r158_value, [$(rows)])
    tl.store($(candidate_vadd_18) + r158_z, r158_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 809).take 5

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
    (fit : rows ≤ limits "candidate_vadd_18") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vmul_32" := by decide +kernel
  have cap1 : 32768 ≤ limits "candidate_vmul_33" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vmul_32" 32768)
    (right : ZeroMemory s "candidate_vmul_33" 32768) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vadd_18" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vadd_18" _ _ i live]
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
    (left : ZeroMemory s "candidate_vmul_32" 32768)
    (right : ZeroMemory s "candidate_vmul_33" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_18" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage809

namespace Stage814

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_14 : RegionName := "candidate_vadd_14"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_34 : RegionName := "candidate_vmul_34"
  triton {
    r159_z = tl.arange($(rows))
    r159_value = (tl.load($(candidate_vadd_14) + ((((r159_z / $(32)) % $(128)) * $(2048)) + (((r159_z / $(4096)) % $(8)) * $(256)) + (r159_z % $(32)) + $(192)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r159_z / $(32)) % $(128)) * $(64)) + (r159_z % $(32))), dtype=tl.bfloat16))
    r159_value = r159_value.to(tl.bfloat16)
    r159_value = tl.broadcast_to(r159_value, [$(rows)])
    tl.store($(candidate_vmul_34) + r159_z, r159_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 814).take 5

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
    (fit : rows ≤ limits "candidate_vmul_34") :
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
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_34" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_34" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 2048) + (((i / 4096) % 8) * 256) + (i % 32) + 192) (by omega)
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
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_34" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage814

namespace Stage819

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_31 : RegionName := "candidate_vmul_31"
  let candidate_vmul_34 : RegionName := "candidate_vmul_34"
  let candidate_vadd_19 : RegionName := "candidate_vadd_19"
  triton {
    r160_z = tl.arange($(rows))
    r160_value = (tl.load($(candidate_vmul_31) + ((((r160_z / $(4096)) % $(8)) * $(4096)) + (((r160_z / $(32)) % $(128)) * $(32)) + (r160_z % $(32))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_34) + ((((r160_z / $(4096)) % $(8)) * $(4096)) + (((r160_z / $(32)) % $(128)) * $(32)) + (r160_z % $(32))), dtype=tl.bfloat16))
    r160_value = r160_value.to(tl.bfloat16)
    r160_value = tl.broadcast_to(r160_value, [$(rows)])
    tl.store($(candidate_vadd_19) + r160_z, r160_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 819).take 5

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
    (fit : rows ≤ limits "candidate_vadd_19") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vmul_31" := by decide +kernel
  have cap1 : 32768 ≤ limits "candidate_vmul_34" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vmul_31" 32768)
    (right : ZeroMemory s "candidate_vmul_34" 32768) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vadd_19" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vadd_19" _ _ i live]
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
    (left : ZeroMemory s "candidate_vmul_31" 32768)
    (right : ZeroMemory s "candidate_vmul_34" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_19" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage819

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.RotaryAdjoint
