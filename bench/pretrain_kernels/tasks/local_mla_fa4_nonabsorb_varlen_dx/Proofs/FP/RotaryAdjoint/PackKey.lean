import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.RotaryAdjoint

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine bf16_mul bf16_add bf16_negate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace PackKey

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_41 : RegionName := "candidate_vto_copy_41"
  let candidate_vadd_20 : RegionName := "candidate_vadd_20"
  let candidate_vcat_10 : RegionName := "candidate_vcat_10"
  triton {
    r182_z = tl.arange($(rows))
    r182_value = tl.where((r182_z % $(320)) < $(256), tl.load($(candidate_vto_copy_41) + ((((r182_z / $(320)) % $(128)) * $(256)) + (((r182_z % $(320)) - $(0)) % $(256))), dtype=tl.bfloat16), tl.load($(candidate_vadd_20) + ((((((((r182_z / $(320)) % $(128)) * $(64)) + ((r182_z % $(320)) - $(256))) / $(64)) % $(128)) * $(64)) + (((((r182_z / $(320)) % $(128)) * $(64)) + ((r182_z % $(320)) - $(256))) % $(64))), dtype=tl.bfloat16))
    r182_value = r182_value.to(tl.bfloat16)
    r182_value = tl.broadcast_to(r182_value, [$(rows)])
    tl.store($(candidate_vcat_10) + r182_z, r182_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 930).take 5

private theorem source : (code 40960).surfaceBody = chunk := rfl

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
    (fit : rows ≤ limits "candidate_vcat_10") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 32768 ≤ limits "candidate_vto_copy_41" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vadd_20" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vto_copy_41" 32768)
    (right : ZeroMemory s "candidate_vadd_20" 8192) :
    ZeroMemory (evaluate rest 40960 s).val "candidate_vcat_10" 40960 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 40960 "candidate_vcat_10" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left (i / 320 % 128 * 256 + i % 320 % 256) (by omega)
  let flat := i / 320 % 128 * 64 + (i % 320 - 256)
  obtain ⟨signRight, observedRight⟩ :=
    right (flat / 64 % 128 * 64 + (i % 320 - 256) % 64) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · rw [observedRight, read_bf]
    exact ⟨signRight, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vto_copy_41" 32768)
    (right : ZeroMemory s "candidate_vadd_20" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vcat_10" 40960 := by
  let ran := evaluate rest 40960 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 40960 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end PackKey

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.RotaryAdjoint
