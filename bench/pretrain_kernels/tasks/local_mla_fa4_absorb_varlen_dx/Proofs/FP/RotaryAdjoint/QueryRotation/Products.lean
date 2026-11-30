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

namespace Stage995

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_11 : RegionName := "candidate_vcat_11"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_46 : RegionName := "candidate_vmul_46"
  triton {
    r197_z = tl.arange($(rows))
    r197_value = (tl.load($(candidate_vcat_11) + ((((r197_z / $(32)) % $(128)) * $(1536)) + (((r197_z / $(4096)) % $(8)) * $(192)) + (r197_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r197_z / $(32)) % $(128)) * $(64)) + (r197_z % $(32))), dtype=tl.bfloat16))
    r197_value = r197_value.to(tl.bfloat16)
    r197_value = tl.broadcast_to(r197_value, [$(rows)])
    tl.store($(candidate_vmul_46) + r197_z, r197_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 995).take 5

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
    (fit : rows ≤ limits "candidate_vmul_46") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 196608 ≤ limits "candidate_vcat_11" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vcat_11" 196608)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_46" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_46" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 160) (by omega)
  obtain ⟨word, observedRight, trigSign, magnitude, finite⟩ := right ((((i / 32) % 128) * 64) + (i % 32)) (by omega)
  rw [observedLeft, observedRight]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := (ZeroWords.mul_finite
    (z := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩ finite).2
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vcat_11" 196608)
    (right : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_46" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage995

namespace Stage1000

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_11 : RegionName := "candidate_vcat_11"
  let candidate_vto_copy_14 : RegionName := "candidate_vto_copy_14"
  let candidate_vmul_47 : RegionName := "candidate_vmul_47"
  triton {
    r198_z = tl.arange($(rows))
    r198_value = (tl.load($(candidate_vcat_11) + ((((r198_z / $(32)) % $(128)) * $(1536)) + (((r198_z / $(4096)) % $(8)) * $(192)) + (r198_z % $(32)) + $(160)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_14) + ((((r198_z / $(32)) % $(128)) * $(64)) + (r198_z % $(32))), dtype=tl.bfloat16))
    r198_value = r198_value.to(tl.bfloat16)
    r198_value = tl.broadcast_to(r198_value, [$(rows)])
    tl.store($(candidate_vmul_47) + r198_z, r198_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1000).take 5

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
    (fit : rows ≤ limits "candidate_vmul_47") :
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
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_47" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_47" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 160) (by omega)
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
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_47" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1000

namespace Stage1005

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_11 : RegionName := "candidate_vcat_11"
  let candidate_vneg_1 : RegionName := "candidate_vneg_1"
  triton {
    r199_z = tl.arange($(rows))
    r199_value = -tl.load($(candidate_vcat_11) + ((((r199_z / $(32)) % $(128)) * $(1536)) + (((r199_z / $(4096)) % $(8)) * $(192)) + (r199_z % $(32)) + $(128)), dtype=tl.bfloat16)
    r199_value = r199_value.to(tl.bfloat16)
    r199_value = tl.broadcast_to(r199_value, [$(rows)])
    tl.store($(candidate_vneg_1) + r199_z, r199_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1005).take 5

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
  have cap0 : 196608 ≤ limits "candidate_vcat_11" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vcat_11" 196608) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vneg_1" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vneg_1" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left ((((i / 32) % 128) * 1536) + (((i / 4096) % 8) * 192) + (i % 32) + 128) (by omega)
  rw [observedLeft]
  simp only [read_bf]
  obtain ⟨sign, word⟩ := ZeroWords.negate
    (x := FP.Value.zero .bf16 signLeft) ⟨signLeft, rfl⟩
  exact ⟨sign, congrArg bf word⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vcat_11" 196608) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_1" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left⟩

#axiomsClean execute
end Stage1005

namespace Stage1010

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_1 : RegionName := "candidate_vneg_1"
  let candidate_vto_copy_15 : RegionName := "candidate_vto_copy_15"
  let candidate_vmul_48 : RegionName := "candidate_vmul_48"
  triton {
    r200_z = tl.arange($(rows))
    r200_value = (tl.load($(candidate_vneg_1) + ((((r200_z / $(4096)) % $(8)) * $(4096)) + (((r200_z / $(32)) % $(128)) * $(32)) + (r200_z % $(32))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_15) + ((((r200_z / $(32)) % $(128)) * $(64)) + (r200_z % $(32))), dtype=tl.bfloat16))
    r200_value = r200_value.to(tl.bfloat16)
    r200_value = tl.broadcast_to(r200_value, [$(rows)])
    tl.store($(candidate_vmul_48) + r200_z, r200_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1010).take 5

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
    (fit : rows ≤ limits "candidate_vmul_48") :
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
    ZeroMemory (evaluate rest 32768 s).val "candidate_vmul_48" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vmul_48" _ _ i live]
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
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_48" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1010

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
