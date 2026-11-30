import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.PointwiseScratch

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.RotaryCorrespondence
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.OutputGather

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (positions input output : RegionName) : ComputeKernel := triton {
    r83_z = tl.arange($(rows))
    r83_value = tl.load($(input) + (((((((tl.load($(positions) + ((r83_z / $(512)) % $(96)), dtype=tl.int64) * $(512)) + (r83_z % $(512))) / $(512)) % $(288)) % $(288)) * $(512)) + ((((tl.load($(positions) + ((r83_z / $(512)) % $(96)), dtype=tl.int64) * $(512)) + (r83_z % $(512))) % $(512)) % $(512))), dtype=tl.bfloat16)
    r83_value = r83_value.to(tl.bfloat16)
    r83_value = tl.broadcast_to(r83_value, [$(rows)])
    tl.store($(output) + r83_z, r83_value)
  }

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
    (((row.tmod 288).tmod 288) * 512 + (col.tmod 512).tmod 512).toNat < 147456 := by
  have rowLimit := Int.tmod_lt_of_pos (row.tmod 288) (show 0 < (288 : Int) by decide)
  have colLimit := Int.tmod_lt_of_pos (col.tmod 512) (show 0 < (512 : Int) by decide)
  omega

theorem safe (rest : Algebra Word) (rows : Nat) (positions input output : RegionName) (s : State Word)
    (limits : RegionName → Nat) (positionBounds : 96 ≤ limits positions) (read : 147456 ≤ limits input) (write : rows ≤ limits output) :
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



theorem selected (rest : Algebra Word) (s : State Word) (positions input output : RegionName)
    (word : FP.Value .bf16) (index : s.mem positions 64 = Cell.mk .int 192)
    (value : s.mem input 98304 = bf word) :
    (evaluate rest 49152 positions input output s).val.mem output 32768 = bf word := by
  simp only [evaluate]
  rw [dense_at 49152 output _ _ 32768 (by decide)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  change Cell.mk .bf16 ((s.mem input _).read .bf16) = _
  rw [show 32768 / 512 % 96 = 64 by decide, index]
  change Cell.mk .bf16 ((s.mem input 98304).read .bf16) = _
  rw [value, read_bf]
  rfl

theorem source : (code 49152 "vcat_4" "vmm_4" "vindex_2").surfaceBody =
    (Kernels.original.surfaceBody.drop 427).take 5 := rfl
#axiomsClean source
#axiomsClean selected
#axiomsClean evaluate
#axiomsClean safe
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.OutputGather
