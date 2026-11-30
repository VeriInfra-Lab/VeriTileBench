import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.RotaryMachine
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (model MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)


open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Negate)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open VeriTile.Triton.FP.PermutePair (store16)

open RotaryMachine (profile machine bf16_negate bf16_add bf16_mul typed_zero)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Stage592

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 592).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vbmm_16_ptr : RegionName := "candidate_vbmm_16"
  let candidate_vbmm_17_ptr : RegionName := "candidate_vbmm_17"
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  triton {
    r115_z = tl.arange($(rows))
    r115_value = (tl.load($(candidate_vbmm_16_ptr) + ((((r115_z / $(256)) % $(256)) * $(256)) + (r115_z % $(256))), dtype=tl.bfloat16) + tl.load($(candidate_vbmm_17_ptr) + ((((r115_z / $(256)) % $(256)) * $(256)) + (r115_z % $(256))), dtype=tl.bfloat16))
    r115_value = r115_value.to(tl.bfloat16)
    r115_value = tl.broadcast_to(r115_value, [$(rows)])
    tl.store($(candidate_vadd_11_ptr) + r115_z, r115_value)
  }

private theorem source : (code 65536).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (write : rows ≤ limits "candidate_vadd_11")
    (bound0 : 65536 ≤ limits "candidate_vbmm_16")
    (bound1 : 65536 ≤ limits "candidate_vbmm_17") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody s := by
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

private theorem positive_words (rest : Algebra Word) (s : State Word)
    (mem0 : MemoryAs s "candidate_vbmm_16" 65536 (fun _ => bf plus16))
    (mem1 : MemoryAs s "candidate_vbmm_17" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate (profile rest) 65536 s).val "candidate_vadd_11" 65536 (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vadd_11" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  unfold MemoryAs at mem0 mem1
  rw [mem0 _ (by omega)]
  rw [mem1 _ (by omega)]
  simp only [read_bf, typed_zero]
  change bf (FP.add .ieeeValue plus16 plus16) = _
  exact congrArg bf (by decide +kernel)

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_positive (rest : Algebra Word) (s : State Word)
    (mem0 : MemoryAs s "candidate_vbmm_16" 65536 (fun _ => bf plus16))
    (mem1 : MemoryAs s "candidate_vbmm_17" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vadd_11" 65536 (fun _ => bf plus16) := by
  let ran := evaluate (profile rest) 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe (profile rest) 65536 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    positive_words rest s mem0 mem1⟩

#axiomsClean execute_positive

end Stage592

namespace Stage597

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 597).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  let candidate_vselect_backward_ptr : RegionName := "candidate_vselect_backward"
  triton {
    r116_z = tl.arange($(rows))
    r116_value = tl.where(($(0) == $(0)), tl.load($(candidate_vadd_11_ptr) + ((((r116_z / $(256)) % $(256)) * $(256)) + (r116_z % $(256))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r116_value = r116_value.to(tl.bfloat16)
    r116_value = tl.broadcast_to(r116_value, [$(rows)])
    tl.store($(candidate_vselect_backward_ptr) + r116_z, r116_value)
  }

private theorem source : (code 65536).surfaceBody = chunk := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word)
    (write : rows ≤ limits "candidate_vselect_backward")
    (bound0 : 65536 ≤ limits "candidate_vadd_11") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody s := by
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

private theorem positive_words (rest : Algebra Word) (s : State Word)
    (mem0 : MemoryAs s "candidate_vadd_11" 65536 (fun _ => bf plus16)) :
    MemoryAs (evaluate (profile rest) 65536 s).val "candidate_vselect_backward" 65536 (fun _ => bf plus16) := by
  intro i live
  simp only [evaluate]
  rw [dense_at 65536 "candidate_vselect_backward" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  unfold MemoryAs at mem0
  rw [mem0 _ (by omega)]
  simp only [read_bf, typed_zero]
  rfl

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute_positive (rest : Algebra Word) (s : State Word)
    (mem0 : MemoryAs s "candidate_vadd_11" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ MemoryAs t "candidate_vselect_backward" 65536 (fun _ => bf plus16) := by
  let ran := evaluate (profile rest) 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe (profile rest) 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    positive_words rest s mem0⟩

#axiomsClean execute_positive

end Stage597

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint
