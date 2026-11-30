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

namespace Stage1136

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vto_copy_71 : RegionName := "candidate_vto_copy_71"
  let candidate_vadd_23 : RegionName := "candidate_vadd_23"
  let candidate_vcat_16 : RegionName := "candidate_vcat_16"
  triton {
    r225_z = tl.arange($(rows))
    r225_value = tl.where((r225_z % $(576)) < $(512), tl.load($(candidate_vto_copy_71) + ((((r225_z / $(576)) % $(128)) * $(512)) + (((r225_z % $(576)) - $(0)) % $(512))), dtype=tl.bfloat16), tl.load($(candidate_vadd_23) + ((((((((r225_z / $(576)) % $(128)) * $(64)) + ((r225_z % $(576)) - $(512))) / $(64)) % $(128)) * $(64)) + (((((r225_z / $(576)) % $(128)) * $(64)) + ((r225_z % $(576)) - $(512))) % $(64))), dtype=tl.bfloat16))
    r225_value = r225_value.to(tl.bfloat16)
    r225_value = tl.broadcast_to(r225_value, [$(rows)])
    tl.store($(candidate_vcat_16) + r225_z, r225_value)
  }

abbrev chunk := (Kernels.candidate.surfaceBody.drop 1136).take 5

private theorem source : (code 73728).surfaceBody = chunk := rfl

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
    (fit : rows ≤ limits "candidate_vcat_16") :
    Safety.traceSafeList (machine rest) limits (code rows).surfaceBody s := by
  have cap0 : 65536 ≤ limits "candidate_vto_copy_71" := by decide +kernel
  have cap1 : 8192 ≤ limits "candidate_vadd_23" := by decide +kernel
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
    (left : ZeroMemory s "candidate_vto_copy_71" 65536)
    (right : ZeroMemory s "candidate_vadd_23" 8192) :
    ZeroMemory (evaluate rest 73728 s).val "candidate_vcat_16" 73728 := by
  intro i live
  simp only [evaluate]
  rw [dense_at 73728 "candidate_vcat_16" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨signLeft, observedLeft⟩ := left (i / 576 % 128 * 512 + i % 576 % 512) (by omega)
  let flat := i / 576 % 128 * 64 + (i % 576 - 512)
  obtain ⟨signRight, observedRight⟩ :=
    right (flat / 64 % 128 * 64 + (i % 576 - 512) % 64) (by omega)
  split
  · rw [observedLeft, read_bf]
    exact ⟨signLeft, rfl⟩
  · rw [observedRight, read_bf]
    exact ⟨signRight, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : ZeroMemory s "candidate_vto_copy_71" 65536)
    (right : ZeroMemory s "candidate_vadd_23" 8192) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vcat_16" 73728 := by
  let ran := evaluate rest 73728 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 73728 s (by decide +kernel)⟩ source,
    words rest s left right⟩

#axiomsClean execute
end Stage1136

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.RotaryAdjoint
