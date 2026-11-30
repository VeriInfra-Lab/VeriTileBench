import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.DenseRoundtrip

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.QueryHeadWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.BufferBounds

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateQueryPack

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (widen)
open QueryHeadWords (HeadZeros)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

inductive Stage where | first | second | third

def rows : Stage → Nat
  | .first => 24576
  | .second => 8192
  | .third => 32768

def output : Stage → RegionName
  | .first => "candidate_vto_copy_22"
  | .second => "candidate_vto_copy_27"
  | .third => "candidate_vto_copy_32"

def offset : Stage → Nat
  | .first => 324
  | .second => 407
  | .third => 490

def code (stage : Stage) (width : Nat) : ComputeKernel :=
  let source : RegionName := "candidate_vcat_4"
  let dest := output stage
  match stage with
  | .first => triton {
      r63_z = tl.arange($(width))
      r63_value = tl.load($(source) + ((((r63_z / $(3072)) % $(8)) * $(8192)) + (((r63_z / $(64)) % $(48)) * $(64)) + (r63_z % $(64))), dtype=tl.bfloat16)
      r63_value = r63_value.to(tl.float32)
      r63_value = tl.broadcast_to(r63_value, [$(width)])
      tl.store($(dest) + r63_z, r63_value)
    }
  | .second => triton {
      r78_z = tl.arange($(width))
      r78_value = tl.load($(source) + ((((r78_z / $(1024)) % $(8)) * $(8192)) + (((r78_z / $(64)) % $(16)) * $(64)) + (r78_z % $(64)) + $(3072)), dtype=tl.bfloat16)
      r78_value = r78_value.to(tl.float32)
      r78_value = tl.broadcast_to(r78_value, [$(width)])
      tl.store($(dest) + r78_z, r78_value)
    }
  | .third => triton {
      r93_z = tl.arange($(width))
      r93_value = tl.load($(source) + ((((r93_z / $(4096)) % $(8)) * $(8192)) + (((r93_z / $(64)) % $(64)) * $(64)) + (r93_z % $(64)) + $(4096)), dtype=tl.bfloat16)
      r93_value = r93_value.to(tl.float32)
      r93_value = tl.broadcast_to(r93_value, [$(width)])
      tl.store($(dest) + r93_z, r93_value)
    }


theorem source (stage : Stage) :
    (code stage (rows stage)).surfaceBody = (Kernels.candidate.surfaceBody.drop (offset stage)).take 5 := by
  cases stage <;> rfl

def evaluate (rest : Algebra Word) (stage : Stage) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code stage rows).surfaceBody state = some t} := by
  cases stage <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, output, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (rest : Algebra Word) (stage : Stage) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (read0 : 65536 ≤ limits "candidate_vcat_4") (out : rows ≤ limits (output stage)) :
    Safety.traceSafeList (model rest) limits (code stage rows).surfaceBody state := by
  cases stage <;>
    simp [code, output, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    simp only [output] at out
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (stage : Stage) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (read0 : 65536 ≤ limits "candidate_vcat_4") (out : rows ≤ limits (output stage)) :
    Trace (model rest) limits (code stage rows).surfaceBody state (evaluate rest stage rows state).val :=
  ⟨(evaluate rest stage rows state).property, safe rest stage rows state limits read0 out⟩


def QueryOrigin (s : State Word) : Prop :=
  ∀ (head : Fin 8) (lane : Fin 64), ∃ sign : Bool,
    s.mem "candidate_vto_copy_22" (head.val * 3072 + lane.val) = fp (FP.Value.zero .fp32 sign)

theorem first_words (M : Algebra Word) (s : State Word)
    (input : HeadZeros s "candidate_vcat_4" 8192 64) :
    QueryOrigin (evaluate M .first 24576 s).val := by
  intro g lane
  let i := g.val * 3072 + lane.val
  have groupFit := g.isLt
  have laneFit := lane.isLt
  have inside : i < 24576 := by
    dsimp [i]
    omega
  have src : i / 3072 % 8 * 8192 + i / 64 % 48 * 64 + i % 64 = g.val * 8192 + lane.val := by
    dsimp [i]
    omega
  obtain ⟨sign, word⟩ := input g lane
  obtain ⟨outputSign, result⟩ := widen (x := FP.Value.zero .bf16 sign) ⟨sign, rfl⟩
  refine ⟨outputSign, ?_⟩
  change (evaluate M .first 24576 s).val.mem "candidate_vto_copy_22" i = _
  simp only [evaluate]
  rw [dense_at 24576 "candidate_vto_copy_22" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [src, word, read_bf]
  exact congrArg fp result

#axiomsClean first_words
#axiomsClean trace
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.CandidateQueryPack
