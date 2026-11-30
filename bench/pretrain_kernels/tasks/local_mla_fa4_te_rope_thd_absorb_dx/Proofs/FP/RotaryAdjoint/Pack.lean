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

namespace Stage1021

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 1021).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vcat_12_ptr : RegionName := "candidate_vcat_12"
  let candidate_vadd_23_ptr : RegionName := "candidate_vadd_23"
  let candidate_vcat_16_ptr : RegionName := "candidate_vcat_16"
  triton {
    r202_z = tl.arange($(rows))
    r202_value = tl.where((r202_z % $(192)) < $(128), tl.load($(candidate_vcat_12_ptr) + ((((((((r202_z / $(192)) % $(128)) * $(1024)) + (((r202_z / $(24576)) % $(8)) * $(128)) + ((r202_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1536)) + (((((((r202_z / $(192)) % $(128)) * $(1024)) + (((r202_z / $(24576)) % $(8)) * $(128)) + ((r202_z % $(192)) - $(0))) / $(128)) % $(8)) * $(192)) + (((((r202_z / $(192)) % $(128)) * $(1024)) + (((r202_z / $(24576)) % $(8)) * $(128)) + ((r202_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(candidate_vadd_23_ptr) + ((((((((r202_z / $(192)) % $(128)) * $(512)) + (((r202_z / $(24576)) % $(8)) * $(64)) + ((r202_z % $(192)) - $(128))) / $(512)) % $(128)) * $(512)) + (((((((r202_z / $(192)) % $(128)) * $(512)) + (((r202_z / $(24576)) % $(8)) * $(64)) + ((r202_z % $(192)) - $(128))) / $(64)) % $(8)) * $(64)) + (((((r202_z / $(192)) % $(128)) * $(512)) + (((r202_z / $(24576)) % $(8)) * $(64)) + ((r202_z % $(192)) - $(128))) % $(64))), dtype=tl.bfloat16))
    r202_value = r202_value.to(tl.bfloat16)
    r202_value = tl.broadcast_to(r202_value, [$(rows)])
    tl.store($(candidate_vcat_16_ptr) + r202_z, r202_value)
  }

private theorem source : (code 196608).surfaceBody = chunk := rfl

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
    (write : rows ≤ limits "candidate_vcat_16")
    (bound0 : 196608 ≤ limits "candidate_vcat_12")
    (bound1 : 65536 ≤ limits "candidate_vadd_23") :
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

private theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (fit : 196608 ≤ rows)
    (input0 : ZeroMemory s "candidate_vcat_12" 196608)
    (input1 : ZeroMemory s "candidate_vadd_23" 65536) :
    ZeroMemory (evaluate rest rows s).val "candidate_vcat_16" 196608 := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vcat_16" _ _ i (live.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  split
  · obtain ⟨sign, cell⟩ := input0 (((((((((i / 192) % 128) * 1024) + (((i / 24576) % 8) * 128) + ((i % 192) - 0)) / 1024) % 128) * 1536) + (((((((i / 192) % 128) * 1024) + (((i / 24576) % 8) * 128) + ((i % 192) - 0)) / 128) % 8) * 192) + (((((i / 192) % 128) * 1024) + (((i / 24576) % 8) * 128) + ((i % 192) - 0)) % 128))) (by omega)
    simp only [Nat.sub_zero] at cell
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩
  · obtain ⟨sign, cell⟩ := input1 (((((((((i / 192) % 128) * 512) + (((i / 24576) % 8) * 64) + ((i % 192) - 128)) / 512) % 128) * 512) + (((((((i / 192) % 128) * 512) + (((i / 24576) % 8) * 64) + ((i % 192) - 128)) / 64) % 8) * 64) + (((((i / 192) % 128) * 512) + (((i / 24576) % 8) * 64) + ((i % 192) - 128)) % 64))) (by omega)
    rw [cell, read_bf]
    exact ⟨sign, rfl⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vcat_12" 196608)
    (input1 : ZeroMemory s "candidate_vadd_23" 65536) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vcat_16" 196608 := by
  let ran := evaluate rest 196608 s
  exact ⟨ran.val, pin ⟨ran.property, safe rest 196608 s (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ source,
    words rest 196608 s (Nat.le_refl _) input0 input1⟩

#axiomsClean execute
end Stage1021

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.RotaryAdjoint
