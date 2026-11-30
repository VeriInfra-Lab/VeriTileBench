import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientZeroWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine bf16_mul bf16_add bf16_negate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Stage986

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 986).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_12_ptr : RegionName := "candidate_vcat_12"
  let candidate_vto_copy_25_ptr : RegionName := "candidate_vto_copy_25"
  let candidate_vmul_46_ptr : RegionName := "candidate_vmul_46"
  triton {
    r195_z = tl.arange($(rows))
    r195_value = (tl.load($(candidate_vcat_12_ptr) + ((((r195_z / $(512)) % $(128)) * $(1536)) + (((r195_z / $(64)) % $(8)) * $(192)) + (r195_z % $(64)) + $(128)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_25_ptr) + ((((r195_z / $(512)) % $(128)) * $(64)) + (r195_z % $(64))), dtype=tl.bfloat16))
    r195_value = r195_value.to(tl.bfloat16)
    r195_value = tl.broadcast_to(r195_value, [$(rows)])
    tl.store($(candidate_vmul_46_ptr) + r195_z, r195_value)
  }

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
    (write : rows ≤ limits "candidate_vmul_46")
    (bound0 : 196608 ≤ limits "candidate_vcat_12")
    (bound1 : 8192 ≤ limits "candidate_vto_copy_25") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vcat_12" 196608)
    (input1 : FiniteMemory s "candidate_vto_copy_25" 8192) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vmul_46" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vmul_46" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 512) % 128) * 1536) + (((i / 64) % 8) * 192) + (i % 64) + 128)) (by omega)
  obtain ⟨word, cell1, trigSign, magnitude, finite⟩ := input1 (((((i / 512) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vcat_12" 196608)
    (input1 : FiniteMemory s "candidate_vto_copy_25" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_46" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage986

namespace Stage991

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 991).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_12_ptr : RegionName := "candidate_vcat_12"
  let candidate_vto_copy_24_ptr : RegionName := "candidate_vto_copy_24"
  let candidate_vmul_47_ptr : RegionName := "candidate_vmul_47"
  triton {
    r196_z = tl.arange($(rows))
    r196_value = (tl.load($(candidate_vcat_12_ptr) + ((((r196_z / $(512)) % $(128)) * $(1536)) + (((r196_z / $(64)) % $(8)) * $(192)) + (r196_z % $(64)) + $(128)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_24_ptr) + ((((r196_z / $(512)) % $(128)) * $(64)) + (r196_z % $(64))), dtype=tl.bfloat16))
    r196_value = r196_value.to(tl.bfloat16)
    r196_value = tl.broadcast_to(r196_value, [$(rows)])
    tl.store($(candidate_vmul_47_ptr) + r196_z, r196_value)
  }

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
    (write : rows ≤ limits "candidate_vmul_47")
    (bound0 : 196608 ≤ limits "candidate_vcat_12")
    (bound1 : 8192 ≤ limits "candidate_vto_copy_24") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vcat_12" 196608)
    (input1 : FiniteMemory s "candidate_vto_copy_24" 8192) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vmul_47" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vmul_47" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 512) % 128) * 1536) + (((i / 64) % 8) * 192) + (i % 64) + 128)) (by omega)
  obtain ⟨word, cell1, trigSign, magnitude, finite⟩ := input1 (((((i / 512) % 128) * 64) + (i % 64))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := (local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.mul_finite (z := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩ finite).2
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vcat_12" 196608)
    (input1 : FiniteMemory s "candidate_vto_copy_24" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vmul_47" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage991

namespace Stage996

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 996).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_46_ptr : RegionName := "candidate_vmul_46"
  let candidate_vselect_backward_2_ptr : RegionName := "candidate_vselect_backward_2"
  triton {
    r197_z = tl.arange($(rows))
    r197_value = tl.where(((r197_z % $(2)) == $(0)), tl.load($(candidate_vmul_46_ptr) + ((((r197_z / $(512)) % $(128)) * $(512)) + (((r197_z / $(64)) % $(8)) * $(64)) + (((r197_z / $(2)) % $(32)) * $(2)) + $(1)), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r197_value = r197_value.to(tl.bfloat16)
    r197_value = tl.broadcast_to(r197_value, [$(rows)])
    tl.store($(candidate_vselect_backward_2_ptr) + r197_z, r197_value)
  }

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
    (write : rows ≤ limits "candidate_vselect_backward_2")
    (bound0 : 65536 ≤ limits "candidate_vmul_46") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_46" 65536) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vselect_backward_2" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vselect_backward_2" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (((i / 2) % 32) * 2) + 1)) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [local_mla_fa4_absorb_varlen_dx.AdjointModel.literal_zero,
      local_mla_fa4_absorb_varlen_dx.AdjointModel.narrow,
      local_mla_fa4_absorb_varlen_dx.GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_46" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vselect_backward_2" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage996

namespace Stage1001

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 1001).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_46_ptr : RegionName := "candidate_vmul_46"
  let candidate_vneg_3_ptr : RegionName := "candidate_vneg_3"
  triton {
    r198_z = tl.arange($(rows))
    r198_value = -tl.load($(candidate_vmul_46_ptr) + ((((r198_z / $(256)) % $(128)) * $(512)) + (((r198_z / $(32)) % $(8)) * $(64)) + ((r198_z % $(32)) * $(2))), dtype=tl.bfloat16)
    r198_value = r198_value.to(tl.bfloat16)
    r198_value = tl.broadcast_to(r198_value, [$(rows)])
    tl.store($(candidate_vneg_3_ptr) + r198_z, r198_value)
  }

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
    (write : rows ≤ limits "candidate_vneg_3")
    (bound0 : 65536 ≤ limits "candidate_vmul_46") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_46" 65536) :
    ZeroMemory (evaluate rest 32768 s).val "candidate_vneg_3" 32768 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 32768 "candidate_vneg_3" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 256) % 128) * 512) + (((i / 32) % 8) * 64) + ((i % 32) * 2))) (by omega)
  rw [cell0]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.negate (x := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_46" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_3" 32768 := by
  let ran := evaluate rest 32768 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 32768 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage1001

namespace Stage1006

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 1006).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vneg_3_ptr : RegionName := "candidate_vneg_3"
  let candidate_vselect_backward_3_ptr : RegionName := "candidate_vselect_backward_3"
  triton {
    r199_z = tl.arange($(rows))
    r199_value = tl.where(((r199_z % $(2)) == $(1)), tl.load($(candidate_vneg_3_ptr) + ((((r199_z / $(512)) % $(128)) * $(256)) + (((r199_z / $(64)) % $(8)) * $(32)) + ((r199_z / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r199_value = r199_value.to(tl.bfloat16)
    r199_value = tl.broadcast_to(r199_value, [$(rows)])
    tl.store($(candidate_vselect_backward_3_ptr) + r199_z, r199_value)
  }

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
    (write : rows ≤ limits "candidate_vselect_backward_3")
    (bound0 : 32768 ≤ limits "candidate_vneg_3") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg_3" 32768) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vselect_backward_3" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vselect_backward_3" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((i / 512) % 128) * 256) + (((i / 64) % 8) * 32) + ((i / 2) % 32))) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  · refine ⟨Bool.false, ?_⟩
    rw [local_mla_fa4_absorb_varlen_dx.AdjointModel.literal_zero,
      local_mla_fa4_absorb_varlen_dx.AdjointModel.narrow,
      local_mla_fa4_absorb_varlen_dx.GradientZeroWords.narrowed] <;> rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vneg_3" 32768) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vselect_backward_3" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0⟩

#axiomsClean execute
end Stage1006

namespace Stage1011

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 1011).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vselect_backward_2_ptr : RegionName := "candidate_vselect_backward_2"
  let candidate_vselect_backward_3_ptr : RegionName := "candidate_vselect_backward_3"
  let candidate_vadd_22_ptr : RegionName := "candidate_vadd_22"
  triton {
    r200_z = tl.arange($(rows))
    r200_value = (tl.load($(candidate_vselect_backward_2_ptr) + ((((r200_z / $(512)) % $(128)) * $(512)) + (((r200_z / $(64)) % $(8)) * $(64)) + (((r200_z / $(2)) % $(32)) * $(2)) + (r200_z % $(2))), dtype=tl.bfloat16) + tl.load($(candidate_vselect_backward_3_ptr) + ((((r200_z / $(512)) % $(128)) * $(512)) + (((r200_z / $(64)) % $(8)) * $(64)) + (((r200_z / $(2)) % $(32)) * $(2)) + (r200_z % $(2))), dtype=tl.bfloat16))
    r200_value = r200_value.to(tl.bfloat16)
    r200_value = tl.broadcast_to(r200_value, [$(rows)])
    tl.store($(candidate_vadd_22_ptr) + r200_z, r200_value)
  }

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
    (write : rows ≤ limits "candidate_vadd_22")
    (bound0 : 65536 ≤ limits "candidate_vselect_backward_2")
    (bound1 : 65536 ≤ limits "candidate_vselect_backward_3") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vselect_backward_2" 65536)
    (input1 : ZeroMemory s "candidate_vselect_backward_3" 65536) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vadd_22" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vadd_22" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (((i / 2) % 32) * 2) + (i % 2))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (((i / 2) % 32) * 2) + (i % 2))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vselect_backward_2" 65536)
    (input1 : ZeroMemory s "candidate_vselect_backward_3" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_22" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage1011

namespace Stage1016

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 1016).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_47_ptr : RegionName := "candidate_vmul_47"
  let candidate_vadd_22_ptr : RegionName := "candidate_vadd_22"
  let candidate_vadd_23_ptr : RegionName := "candidate_vadd_23"
  triton {
    r201_z = tl.arange($(rows))
    r201_value = (tl.load($(candidate_vmul_47_ptr) + ((((r201_z / $(512)) % $(128)) * $(512)) + (((r201_z / $(64)) % $(8)) * $(64)) + (r201_z % $(64))), dtype=tl.bfloat16) + tl.load($(candidate_vadd_22_ptr) + ((((r201_z / $(512)) % $(128)) * $(512)) + (((r201_z / $(64)) % $(8)) * $(64)) + (((((((r201_z / $(512)) % $(128)) * $(512)) + (((r201_z / $(64)) % $(8)) * $(64)) + (r201_z % $(64))) / $(2)) % $(32)) * $(2)) + (((((r201_z / $(512)) % $(128)) * $(512)) + (((r201_z / $(64)) % $(8)) * $(64)) + (r201_z % $(64))) % $(2))), dtype=tl.bfloat16))
    r201_value = r201_value.to(tl.bfloat16)
    r201_value = tl.broadcast_to(r201_value, [$(rows)])
    tl.store($(candidate_vadd_23_ptr) + r201_z, r201_value)
  }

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
    (write : rows ≤ limits "candidate_vadd_23")
    (bound0 : 65536 ≤ limits "candidate_vmul_47")
    (bound1 : 65536 ≤ limits "candidate_vadd_22") :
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
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound0
    | exact Nat.lt_of_lt_of_le (by first | omega | split <;> omega) bound1

private theorem words (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_47" 65536)
    (input1 : ZeroMemory s "candidate_vadd_22" 65536) :
    ZeroMemory (evaluate rest 65536 s).val "candidate_vadd_23" 65536 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vadd_23" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (i % 64))) (by omega)
  obtain ⟨sign1, cell1⟩ := input1 (((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (((((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (i % 64)) / 2) % 32) * 2) + (((((i / 512) % 128) * 512) + (((i / 64) % 8) * 64) + (i % 64)) % 2))) (by omega)
  rw [cell0, cell1]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords.add (x := FP.Value.zero .bf16 sign0)
    (y := FP.Value.zero .bf16 sign1) ⟨sign0, rfl⟩ ⟨sign1, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_47" 65536)
    (input1 : ZeroMemory s "candidate_vadd_22" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vadd_23" 65536 := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s input0 input1⟩

#axiomsClean execute
end Stage1016

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjoint
