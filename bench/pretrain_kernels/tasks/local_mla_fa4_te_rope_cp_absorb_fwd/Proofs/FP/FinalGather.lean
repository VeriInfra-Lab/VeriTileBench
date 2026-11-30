import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice1389

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.FinalGather

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body)
open CandidatePrefix (next)
open Pointwise.Slice1389

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

def code (rows : Nat) (positions input output : RegionName) : ComputeKernel := triton {
    r263_z = tl.arange($(rows))
    r263_value = tl.load($(input) + (((((((tl.load($(positions) + ((r263_z / $(512)) % $(128)), dtype=tl.int64) * $(512)) + (r263_z % $(512))) / $(512)) % $(128)) % $(128)) * $(512)) + ((((tl.load($(positions) + ((r263_z / $(512)) % $(128)), dtype=tl.int64) * $(512)) + (r263_z % $(512))) % $(512)) % $(512))), dtype=tl.bfloat16)
    r263_value = r263_value.to(tl.bfloat16)
    r263_value = tl.broadcast_to(r263_value, [$(rows)])
    tl.store($(output) + r263_z, r263_value)
  }

private theorem exact_source (reuse : Bool) :
    (code 65536 SortPublish.indices "candidate_vmm_27" "candidate_vindex_3").surfaceBody =
      slice (body reuse) 1424 5 := by
  cases reuse <;> rfl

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
    (((row.tmod 128).tmod 128) * 512 + (col.tmod 512).tmod 512).toNat < 65536 := by
  have rowLimit := Int.tmod_lt_of_pos (row.tmod 128) (show 0 < (128 : Int) by decide)
  have colLimit := Int.tmod_lt_of_pos (col.tmod 512) (show 0 < (512 : Int) by decide)
  omega

theorem safe (rest : Algebra Word) (rows : Nat) (positions input output : RegionName) (s : State Word)
    (limits : RegionName → Nat) (positionBounds : 128 ≤ limits positions) (read : 65536 ≤ limits input) (write : rows ≤ limits output) :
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




private theorem sorted_first (s : State Word) (data : SortPublish.sortedIndices s) :
    s.mem SortPublish.indices 0 = Cell.mk .int 0 := by
  have observed := data (0 : Fin Positions.width)
  have zero : Int.ofNat (Positions.inverse (0 : Fin Positions.width)).val = 0 := by decide +kernel
  simpa only [zero] using observed

private theorem gather_first (rest : Algebra Word) (n : Nat) (s : State Word)
    (inside : 0 < n) (data : s.mem "candidate_vmm_27" 0 = bf plus16)
    (indices : SortPublish.sortedIndices s) :
    (evaluate rest n SortPublish.indices "candidate_vmm_27" "candidate_vindex_3" s).val.mem
      "candidate_vindex_3" 0 = bf plus16 := by
  have first := sorted_first s indices
  simp only [evaluate]
  erw [dense_at n "candidate_vindex_3" _ _ 0 inside]
  simp [bop, numeric, numericLt, Broadcast.leftIndex, Broadcast.rightIndex,
    IntegerExpr.sameShape, integralMod, integralFloorDiv, ofFloat, toFloat, first, Cell.read_same]
  erw [data, read_bf]
  rfl

private theorem copy_first (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (inside : 0 < n) (data : s.mem "candidate_vindex_3" 0 = bf plus16) :
    (At1429.evaluate rest n reuse s).val.mem "out" 0 = bf plus16 := by
  simp only [At1429.evaluate]
  erw [dense_at n "out" _ _ 0 inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv, ofFloat, toFloat]
  erw [data, read_bf]
  rfl

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (data : s.mem "candidate_vmm_27" 0 = bf plus16) (indices : SortPublish.sortedIndices s) :
    ∃ t, Trace (model rest) (limits reuse) (slice (body reuse) 1424 9) s t ∧ t.mem "out" 0 = bf plus16 := by
  let a := (evaluate rest 65536 SortPublish.indices "candidate_vmm_27" "candidate_vindex_3" s).val
  let t := (At1429.evaluate rest 65536 reuse a).val
  have combinedTrace : Trace (model rest) (limits reuse)
      (code 65536 SortPublish.indices "candidate_vmm_27" "candidate_vindex_3").surfaceBody s a :=
    ⟨(evaluate rest 65536 SortPublish.indices "candidate_vmm_27" "candidate_vindex_3" s).property,
      safe rest 65536 SortPublish.indices "candidate_vmm_27" "candidate_vindex_3" s (limits reuse)
        (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩
  have gather := pin combinedTrace (exact_source reuse)
  have done := At1429.evaluate_trace rest reuse a
  exact ⟨t, next 1424 5 4 gather done, copy_first rest 65536 reuse a (by decide)
    (gather_first rest 65536 s (by decide) data indices)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.FinalGather
