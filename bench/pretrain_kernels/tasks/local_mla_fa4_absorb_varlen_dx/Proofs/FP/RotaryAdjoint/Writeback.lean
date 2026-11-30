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

namespace Stage1236

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmm_11 : RegionName := "candidate_vmm_11"
  let candidate_vmm_13 : RegionName := "candidate_vmm_13"
  let candidate_vadd_27 : RegionName := "candidate_vadd_27"
  triton {
    r243_z = tl.arange($(rows))
    r243_value = (tl.load($(candidate_vmm_11) + ((((r243_z / $(512)) % $(128)) * $(512)) + (r243_z % $(512))), dtype=tl.bfloat16) + tl.load($(candidate_vmm_13) + ((((r243_z / $(512)) % $(128)) * $(512)) + (r243_z % $(512))), dtype=tl.bfloat16))
    r243_value = r243_value.to(tl.bfloat16)
    r243_value = tl.broadcast_to(r243_value, [$(rows)])
    tl.store($(candidate_vadd_27) + r243_z, r243_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1236).take 5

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
    (fit : rows ≤ limits "candidate_vadd_27") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 65536 ≤ limits "candidate_vmm_11" := by decide +kernel
  have cap1 : 65536 ≤ limits "candidate_vmm_13" := by decide +kernel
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
    (left : MemoryAs s "candidate_vmm_11" 65536 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vmm_13" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest 65536 s).val "candidate_vadd_27" 65536 (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vadd_27" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  rw [left ((((i / 512) % 128) * 512) + (i % 512)) (by omega)]
  rw [right ((((i / 512) % 128) * 512) + (i % 512)) (by omega)]
  simp only [read_bf]
  change bf (FP.add .ieeeValue plus16 plus16) = bf plus16
  exact congrArg bf (by decide +kernel)

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vmm_11" 65536 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vmm_13" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vadd_27" 65536 (fun _ => bf plus16) := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1236

namespace Stage1241

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_27 : RegionName := "candidate_vadd_27"
  let out : RegionName := "out"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(candidate_vadd_27) + ((((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out) + z, value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1241).take 4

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
    (fit : rows ≤ limits "out") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 65536 ≤ limits "candidate_vadd_27" := by decide +kernel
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
    (left : MemoryAs s "candidate_vadd_27" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate rest 65536 s).val "out" 65536 (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "out" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  rw [left (i / 512 % 128 * 512 + i % 512) (by omega)]
  simp only [read_bf]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vadd_27" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "out" 65536 (fun _ => bf plus16) := by
  let ran := evaluate rest 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 65536 s (by decide +kernel)⟩ source,
    words rest s left⟩

#axiomsClean execute
end Stage1241

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
