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
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

namespace Stage652

private abbrev chunk := (Kernels.candidate.surfaceBody.drop 652).take 5

private def code (rows : Nat) : ComputeKernel :=
  let candidate_vmul_29_ptr : RegionName := "candidate_vmul_29"
  let candidate_vneg_3_ptr : RegionName := "candidate_vneg_3"
  triton {
    r127_z = tl.arange($(rows))
    r127_value = -tl.load($(candidate_vmul_29_ptr) + ((((r127_z / $(512)) % $(128)) * $(1024)) + (((r127_z / $(256)) % $(2)) * $(512)) + (((r127_z / $(32)) % $(8)) * $(64)) + ((r127_z % $(32)) * $(2))), dtype=tl.bfloat16)
    r127_value = r127_value.to(tl.bfloat16)
    r127_value = tl.broadcast_to(r127_value, [$(rows)])
    tl.store($(candidate_vneg_3_ptr) + r127_z, r127_value)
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
    (write : rows ≤ limits "candidate_vneg_3")
    (bound0 : 131072 ≤ limits "candidate_vmul_29") :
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

private theorem words (rest : Algebra Word) (s : State Word) (rows : Nat) (fits : rows ≤ 65536)
    (input0 : ZeroMemory s "candidate_vmul_29" 131072) :
    ZeroMemory (evaluate (profile rest) rows s).val "candidate_vneg_3" rows := by
  intro i live
  simp only [evaluate]
  rw [dense_at rows "candidate_vneg_3" _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat,
    toFloat, Fin.val_mk, Nat.sub_zero, bf16_mul, bf16_add, bf16_negate]
  obtain ⟨sign0, cell0⟩ := input0 (((((i / 512) % 128) * 1024) + (((i / 256) % 2) * 512) + (((i / 32) % 8) * 64) + ((i % 32) * 2))) (by omega)
  rw [cell0]
  simp only [read_bf]
  obtain ⟨sign, out⟩ := ZeroWords.negate (x := FP.Value.zero .bf16 sign0) ⟨sign0, rfl⟩
  exact ⟨sign, congrArg bf out⟩

attribute [local irreducible] evaluate Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : ZeroMemory s "candidate_vmul_29" 131072) :
    ∃ t, Trace (machine rest) limits chunk s t ∧ ZeroMemory t "candidate_vneg_3" 65536 := by
  let ran := evaluate (profile rest) 65536 s
  exact ⟨ran.val, pin ⟨ran.property, safe (profile rest) 65536 s (by decide +kernel) (by decide +kernel)⟩ source,
    words rest s 65536 (Nat.le_refl _) input0⟩

#axiomsClean execute
end Stage652


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryAdjoint
