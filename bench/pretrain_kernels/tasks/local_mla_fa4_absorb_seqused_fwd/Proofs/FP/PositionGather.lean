import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.PointwiseScratch

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.RotaryCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PositionGather

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp model canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (positions input output : RegionName) : ComputeKernel := triton {
    r24_z = tl.arange($(rows))
    r24_value = tl.load($(input) + (((((((tl.load($(positions) + ((r24_z / $(64)) % $(288)), dtype=tl.int64) * $(64)) + (r24_z % $(64))) / $(64)) % $(288)) % $(288)) * $(64)) + ((((tl.load($(positions) + ((r24_z / $(64)) % $(288)), dtype=tl.int64) * $(64)) + (r24_z % $(64))) % $(64)) % $(64))), dtype=tl.float32)
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(rows)])
    tl.store($(output) + r24_z, r24_value)
  }

def nameMap : Renaming :=
  ⟨(List.formPerm (["r24_z", "r26_z"] : List RegName))
    |>.trans (List.formPerm (["r24_value", "r26_value"] : List RegName)), Equiv.refl _⟩

private abbrev refBody := Kernels.original.surfaceBody

theorem reference_cosine :
    (code 18432 "vcat" "vcos" "vindex").surfaceBody = (refBody.drop 119).take 5 := rfl

theorem reference_sine :
    ProgramCorrespondence (nameMap) (code 18432 "vcat" "vsin" "vindex_1").surfaceBody
      ((refBody.drop 129).take 5) := by
  prove_rotary_correspondence

def evaluate (rest : Algebra Word) (rows : Nat) (positions input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (code rows positions input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem signed_multiple (x width : Int) :
    (if x < 0 then -(width * ((-x) / width)) else width * (x / width)) = width * x.tdiv width := by
  by_cases nonnegative : 0 ≤ x
  · rw [if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg nonnegative]
  · have divided : x.tdiv width = -((-x) / width) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -x by omega), Int.neg_tdiv, Int.neg_neg]
    rw [if_pos (by omega), divided, Int.mul_neg]

private theorem signed_sum_multiple (x y width : Int) :
    (if x + y < 0 then -(width * ((-y + -x) / width)) else width * ((x + y) / width)) =
      width * (x + y).tdiv width := by
  rw [← Int.neg_add, Int.add_comm y x]
  exact signed_multiple (x + y) width

private theorem signed_sub_multiple (x y width : Int) :
    (if x < y then -(width * ((y - x) / width)) else width * ((x - y) / width)) =
      width * (x - y).tdiv width := by
  have cmp : (x - y < 0) = (x < y) := propext (by omega)
  simpa only [cmp, Int.neg_sub] using signed_multiple (x - y) width

private theorem bounded_index (row col : Int) :
    (((row.tmod 288).tmod 288) * 64 + (col.tmod 64).tmod 64).toNat < 18432 := by
  have rowLimit := Int.tmod_lt_of_pos (row.tmod 288) (show 0 < (288 : Int) by decide)
  have colLimit := Int.tmod_lt_of_pos (col.tmod 64) (show 0 < (64 : Int) by decide)
  omega

theorem safe (rest : Algebra Word) (rows : Nat) (positions input output : RegionName) (s : State Word)
    (limits : RegionName → Nat) (positionBounds : 288 ≤ limits positions) (read : 18432 ≤ limits input) (write : rows ≤ limits output) :
    Safety.traceSafeList (model rest) limits (code rows positions input output).surfaceBody s := by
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
    | exact Nat.lt_of_lt_of_le (by omega) positionBounds
    | refine Nat.lt_of_lt_of_le ?_ read
      simp only [Int.neg_mul, signed_sum_multiple, signed_multiple, signed_sub_multiple]
      simp only [← Int.tmod_def]
      exact bounded_index _ _



#axiomsClean evaluate
#axiomsClean safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PositionGather
